-- Appended after a trusted source file (import Lean is added by the driver).
-- The output is an explanatory tree, NOT a lossless Expr serialization.
namespace LeanDuetExtract
open Lean Meta Elab Command

def node (path : String) (editable : Bool) (scope : Array Json) (kind term type : String) (children : Array Json := #[])
    (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("kind", toJson kind), ("term", toJson term), ("type", toJson type),
    ("children", Json.arr children), ("path", toJson path), ("editable", toJson editable), ("scope", Json.arr scope)] ++ extra)

def binderTag : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instance"

-- Preserve variable occurrences and proof constructors: not definitional equality.
-- Alpha-renaming and source metadata are ignored; binder visibility is retained
-- separately so inferred structures are not narrated as arbitrary objects.
partial def shape (e : Expr) : Expr :=
  match e with
  | .mdata _ b => shape b
  | .lam _ t b _ => .lam .anonymous (shape t) (shape b) BinderInfo.default
  | .forallE _ t b _ => .forallE .anonymous (shape t) (shape b) BinderInfo.default
  | .letE _ t v b _ => .letE .anonymous (shape t) (shape v) (shape b) false
  | .app f a => .app (shape f) (shape a)
  | .proj n i b => .proj n i (shape b)
  | _ => e

def sameShape (a b : Expr) : Bool := Expr.equal (shape a) (shape b)

/-- Syntactic dependency in a local declaration's type. -/
def declTypeDepends (d : LocalDecl) (id : FVarId) : Bool :=
  d.type.containsFVar id

/-- Syntactic dependency in a local let value. -/
def declValueDepends (d : LocalDecl) (id : FVarId) : Bool :=
  match d.value? with
  | some v => v.containsFVar id
  | none => false

/-- The transitive telescope closure uses both declaration types and let values. -/
def declDepends (d : LocalDecl) (id : FVarId) : Bool :=
  declTypeDepends d id || declValueDepends d id

/-- The local context is ordered by introduction. Close the used declarations
    backwards through their dependent types and local definitions. -/
def referencedContext (goal term : Expr) : MetaM (Array LocalDecl × Array FVarId) := do
  let mut locals : Array LocalDecl := #[]
  for d in (← getLCtx) do
    locals := locals.push d
  let mut needed : Array FVarId := #[]
  for d in locals do
    if term.containsFVar d.fvarId || goal.containsFVar d.fvarId then
      needed := needed.push d.fvarId
  for d in locals.reverse do
    if needed.contains d.fvarId then
      for earlier in locals do
        if earlier.index < d.index && declDepends d earlier.fvarId && !needed.contains earlier.fvarId then
          needed := needed.push earlier.fvarId
  return (locals, needed)

/-- Display the same dependency closure used for proof abstraction. -/
def localScope (goal : Expr) (editable : Bool) (term : Expr) : MetaM (Array Json) := do
  let (locals, needed) ← referencedContext goal term
  let mut entries := #[]
  for d in locals do
    if !d.isImplementationDetail then
      let matchesType ← if editable then isDefEq d.type goal else pure false
      let mut dependencies : Array Json := #[]
      let mut typeDependencies : Array Json := #[]
      let mut valueDependencies : Array Json := #[]
      let mut hiddenDependencies := 0
      let mut hiddenTypeDependencies := 0
      let mut hiddenValueDependencies := 0
      for earlier in locals do
        if earlier.index < d.index then
          let typeDepends := declTypeDepends d earlier.fvarId
          let valueDepends := declValueDepends d earlier.fvarId
          if typeDepends || valueDepends then
            if earlier.isImplementationDetail then
              hiddenDependencies := hiddenDependencies + 1
            else
              dependencies := dependencies.push (toJson earlier.index)
          if typeDepends then
            if earlier.isImplementationDetail then
              hiddenTypeDependencies := hiddenTypeDependencies + 1
            else
              typeDependencies := typeDependencies.push (toJson earlier.index)
          if valueDepends then
            if earlier.isImplementationDetail then
              hiddenValueDependencies := hiddenValueDependencies + 1
            else
              valueDependencies := valueDependencies.push (toJson earlier.index)
      entries := entries.push (Json.mkObj [
        ("matchesGoal", toJson matchesType), ("name", toJson d.userName.toString),
        ("contextIndex", toJson d.index), ("dependsOn", Json.arr dependencies),
        ("dependsOnType", Json.arr typeDependencies),
        ("dependsOnValue", Json.arr valueDependencies),
        ("hiddenDependencies", toJson hiddenDependencies),
        ("hiddenTypeDependencies", toJson hiddenTypeDependencies),
        ("hiddenValueDependencies", toJson hiddenValueDependencies),
        ("usedInTerm", toJson (term.containsFVar d.fvarId)),
        ("usedInType", toJson (goal.containsFVar d.fvarId)),
        ("neededForContext", toJson (needed.contains d.fvarId)),
        ("type", toJson (← ppExpr d.type).pretty)])
  return entries

-- Bounded local application search. Instantiate a single explicit dependent
-- binder with a local object, then compare the resulting proposition in Lean.
def localApplications (goal : Expr) : MetaM (Array Json) := do
  let mut locals : Array LocalDecl := #[]
  for d in (← getLCtx) do
    if !d.isImplementationDetail && locals.size < 24 then
      locals := locals.push d
  let mut results := #[]
  for f in locals do
    let ty ← whnf f.type
    match ty with
    | .forallE _ domain body .default =>
      for a in locals do
        if results.size < 8 then
          if ← isDefEq a.type domain then
            let resultType := body.instantiate1 (mkFVar a.fvarId)
            if ← isDefEq resultType goal then
              results := results.push (Json.mkObj [
                ("function", toJson f.userName.toString),
                ("argument", toJson a.userName.toString),
                ("type", toJson (← ppExpr resultType).pretty)])
    | _ => pure ()
  return results

def isWitnessArg (head : Expr) (i : Nat) : Bool :=
  match head with
  | .const n _ => n == `Exists.intro && i == 2
  | _ => false

/- Lean may elaborate tactic `have` declarations in propositions through
   `letFun value (fun h : P => body)` instead of retaining an Expr.letE node.
   Recognize this only when Lean itself confirms that replacing the application
   with the corresponding let is definitionally equal. -/
private def propositionLetParts? (e : Expr) : MetaM (Option (Name × Expr × Expr × Expr)) := do
  let .const headName _ := e.getAppFn | return none
  unless headName == `letFun do return none
  let args := e.getAppArgs
  if args.size < 2 then return none
  let value := args[args.size - 2]!
  let .lam binder binderType body _ := args[args.size - 1]! | return none
  unless ← isProp binderType do return none
  unless ← isDefEq (← inferType value) binderType do return none
  unless ← isDefEq e (.letE binder binderType value body false) do return none
  return some (binder, binderType, value, body)

partial def inspect (e : Expr) (fuel : Nat) (path : String := "root") (suggestions : Bool := true) : MetaM Json := do
  let term := (← ppExpr e).pretty
  let ty ← inferType e
  let typ := (← ppExpr ty).pretty
  -- Binder display names are not part of a proposition's scoped structure.
  -- Keep the readable type above, and expose a second comparison view that
  -- erases only binder names while retaining variable occurrences and heads.
  let typeShape := (← ppExpr (shape ty)).pretty
  let editable ← isProp ty
  let scope ← localScope ty editable e
  if fuel == 0 then
    return node path editable scope "opaque" term typ #[] [
      ("truncated", toJson true), ("typeShape", toJson typeShape)]
  match e with
  | .lam n t b bi =>
      let binderType := (← ppExpr t).pretty
      let kind := if ← isProp t then "assume" else if bi == .instImplicit then "instance" else "introduce"
      withLocalDecl n bi t fun x => do
        let child ← inspect (b.instantiate1 x) (fuel - 1) (path ++ "/body") suggestions
        return node path editable scope kind term typ #[child]
          [("binder", toJson n.toString), ("binderType", toJson binderType),
            ("binderInfo", toJson (binderTag bi)),
            ("typeShape", toJson typeShape)]
  | .letE n t v b _ =>
      let binderType := (← ppExpr t).pretty
      let propositionBinding ← isProp t
      let value ← inspect v (fuel - 1) (path ++ "/value") suggestions
      withLetDecl n t v fun x => do
        let body ← inspect (b.instantiate1 x) (fuel - 1) (path ++ "/body") suggestions
        return node path editable scope "let" term typ #[value, body]
          [("binder", toJson n.toString), ("binderType", toJson binderType),
            ("binderInfo", toJson "explicit"),
            ("propositionBinding", toJson propositionBinding),
            ("typeShape", toJson typeShape)]
  | .app .. =>
      if let some (binder, binderType, value, body) ← propositionLetParts? e then
        let valueNode ← inspect value (fuel - 1) (path ++ "/value") suggestions
        return ← withLetDecl binder binderType value fun x => do
          let bodyNode ← inspect (body.instantiate1 x) (fuel - 1) (path ++ "/body") suggestions
          return node path editable scope "let" term typ #[valueNode, bodyNode]
            [("binder", toJson binder.toString), ("binderType", toJson (← ppExpr binderType).pretty),
              ("binderInfo", toJson "explicit"), ("propositionBinding", toJson true),
              ("typeShape", toJson typeShape), ("encoding", toJson "letFun")]
      let alternatives ← if editable && suggestions then localApplications ty else pure #[]
      let head := e.getAppFn
      let headText := (← ppExpr head).pretty
      let headType := (← ppExpr (← inferType head)).pretty
      let mut children := #[]
      let mut omittedProofArguments := 0
      let args := e.getAppArgs
      for i in [:args.size] do
        let a := args[i]!
        let argPath := path ++ "/arg" ++ toString i
        if isWitnessArg head i then
          let aType ← inferType a
          let aScope ← localScope aType true a
          children := children.push (node argPath true aScope "witness"
            (← ppExpr a).pretty (← ppExpr aType).pretty)
        else if ← isProp (← inferType a) then
          if children.size < 8 then
            children := children.push (← inspect a (fuel - 1) argPath suggestions)
          else
            omittedProofArguments := omittedProofArguments + 1
      let ref := match head with
        | .const n _ => n.toString
        | _ => headText
      return node path editable scope "apply" term typ children
        [("reference", toJson ref), ("referenceType", toJson headType), ("applications", Json.arr alternatives), ("argumentCount", toJson args.size),
          ("typeShape", toJson typeShape),
          ("omittedProofArguments", toJson omittedProofArguments)]
  | .const n _ =>
      return node path editable scope "reference" term typ #[] [
        ("reference", toJson n.toString), ("typeShape", toJson typeShape)]
  | .fvar _ =>
      return node path editable scope "hypothesis" term typ #[] [("typeShape", toJson typeShape)]
  | .mdata _ body => inspect body (fuel - 1) path suggestions
  | _ =>
      return node path editable scope "opaque" term typ #[] [("typeShape", toJson typeShape)]

elab "#duet_extract " n:ident : command => do
  liftTermElabM do
    let ci ← getConstInfo n.getId
    match ci with
    | .thmInfo v =>
      let result ← inspect v.value 16
      let j := Json.mkObj [("schema", toJson (1 : Nat)), ("declaration", toJson n.getId.toString),
        ("tree", result)]
      logInfo m!"LEANDUET_JSON:{j.compress}"
    | _ => throwError "Expected a theorem"

/-- Reading-only profile: do not search alternative local applications at every occurrence. -/
elab "#duet_extract_fast " n:ident : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let result ← inspect v.value 16 "root" false
    let j := Json.mkObj [("schema", toJson (1 : Nat)), ("declaration", toJson n.getId.toString),
      ("profile", toJson "reading"), ("tree", result),
      ("typeConstants", toJson (v.type.getUsedConstants.map Name.toString)),
      ("proofConstants", toJson (v.value.getUsedConstants.map Name.toString))]
    logInfo m!"LEANDUET_JSON:{j.compress}"

/-- Rebuild exactly one expression path, elaborating the replacement in its actual scope. -/
partial def replaceAt (e : Expr) (path : List String) (stx : Syntax)
    (allowWitness : Bool := false) : TermElabM (Expr × String × String) := do
  match path with
  | [] =>
    let ty ← inferType e
    unless allowWitness || (← isProp ty) do throwError "Only proofs and existential witness positions are editable"
    let value ← Term.elabTermEnsuringType stx (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let value ← instantiateMVars value
    if value.hasMVar || value.hasLevelMVar then throwError "Unresolved metavariables in replacement"
    Lean.Meta.check value
    unless ← isDefEq (← inferType value) ty do throwError "Replacement has the wrong local type"
    return (value, (← ppExpr ty).pretty, (← ppExpr e).pretty)
  | p :: rest =>
    match e with
    | .mdata md body =>
      let (v, ty, old) ← replaceAt body path stx
      return (.mdata md v, ty, old)
    | .lam n t b bi =>
      unless p == "body" do throwError "Invalid lambda path"
      withLocalDecl n bi t fun x => do
        let (v, ty, old) ← replaceAt (b.instantiate1 x) rest stx
        return (.lam n t (v.abstract #[x]) bi, ty, old)
    | .letE n t v b nd =>
      if p == "value" then
        let (v', ty, old) ← replaceAt v rest stx
        return (.letE n t v' b nd, ty, old)
      else if p == "body" then
        withLetDecl n t v fun x => do
          let (b', ty, old) ← replaceAt (b.instantiate1 x) rest stx
          return (.letE n t v (b'.abstract #[x]) nd, ty, old)
      else throwError "Invalid let path"
    | .app .. =>
      match ← propositionLetParts? e with
      | some _ =>
        let args := e.getAppArgs
        if p == "value" then
          let valueIndex := args.size - 2
          let (value, ty, old) ← replaceAt args[valueIndex]! rest stx
          return (mkAppN e.getAppFn (args.set! valueIndex value), ty, old)
        else if p == "body" then
          let .lam binder binderType body binderInfo := args[args.size - 1]! |
            throwError "Malformed proposition-valued letFun binding"
          let value := args[args.size - 2]!
          withLetDecl binder binderType value fun x => do
            let (body', ty, old) ← replaceAt (body.instantiate1 x) rest stx
            let lambda' := .lam binder binderType (body'.abstract #[x]) binderInfo
            return (mkAppN e.getAppFn (args.set! (args.size - 1) lambda'), ty, old)
        else throwError "Invalid local proof binding path"
      | none =>
        unless p.startsWith "arg" do throwError "Invalid application path"
        let some i := (String.mk (p.toList.drop 3)).toNat? | throwError "Invalid argument index"
        let args := e.getAppArgs
        unless i < args.size do throwError "Argument index out of bounds"
        let (v, ty, old) ← replaceAt args[i]! rest stx (isWitnessArg e.getAppFn i && rest.isEmpty)
        return (mkAppN e.getAppFn (args.set! i v), ty, old)
    | _ => throwError "Invalid expression path"

/-- No self-reference, including auxiliary declarations under the theorem name. -/
partial def mentions (e : Expr) (forbidden : Name) : Bool :=
  match e with
  | .const n _ => forbidden.isPrefixOf n
  | .app f a => mentions f forbidden || mentions a forbidden
  | .lam _ t b _ | .forallE _ t b _ => mentions t forbidden || mentions b forbidden
  | .letE _ t v b _ => mentions t forbidden || mentions v forbidden || mentions b forbidden
  | .mdata _ b | .proj _ _ b => mentions b forbidden
  | _ => false

/-- Inspect an elaborated local declaration, distinguishing proof obligations
    from data bindings. Neither mode solves a goal. -/
private def traceBinding (n : Name) (proofOnly : Bool) : MetaM Unit := do
  -- Resolve through Lean's lexical user-name lookup. Scanning all declarations
  -- and rejecting duplicate display names loses the identity selected by
  -- ordinary elaboration when an inner binder shadows an outer one.
  let d ← getLocalDeclFromUserName n
  if d.isImplementationDetail then
    throwError "Intermediate binding is not user-visible: {n}"
  let ty ← instantiateMVars d.type
  if ty.hasMVar || ty.hasLevelMVar then
    throwError "The intermediate binding has unresolved type information: {n}"
  if proofOnly then
    unless ← isProp ty do throwError "An intermediate fact must be a proposition: {n}"
  let j := Json.mkObj [("name", toJson n.toString), ("type", toJson (← ppExpr ty).pretty)]
  logInfo m!"LEANDUET_BINDING:{j.compress}"

elab "duet_trace " n:ident : tactic => Elab.Tactic.withMainContext do
  traceBinding n.getId true

elab "duet_trace_object " n:ident : tactic => Elab.Tactic.withMainContext do
  traceBinding n.getId false

elab "#duet_patch " n:ident path:str replacement:str : command => do
  liftTermElabM do
    let ci ← getConstInfo n.getId
    match ci with
    | .thmInfo v =>
      unless v.levelParams.isEmpty do
        throwError "Universe-polymorphic theorem export is not yet supported"
      let parts := path.getString.splitOn "/"
      unless parts.head? == some "root" do throwError "Invalid root path"
      let stx ← match Parser.runParserCategory (← getEnv) `term replacement.getString with
        | .ok stx => pure stx
        | .error err => throwError "{err}"
      let (newProof, localType, oldTerm) ← replaceAt v.value (parts.drop 1) stx
      if newProof.hasMVar || newProof.hasLevelMVar || newProof.hasFVar || newProof.hasLooseBVars then
        throwError "Rebuilt proof is not closed"
      if mentions newProof n.getId || mentions newProof `sorryAx then
        throwError "Replacement refers to the original theorem or an incomplete proof"
      Lean.Meta.check newProof
      unless ← isDefEq (← inferType newProof) v.type do
        throwError "The entire proof no longer has the original type"
      -- Declaration types must stand alone, without expected-type information.
      let typeText ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true |>.setBool `pp.piBinderTypes true |>.setBool `pp.explicit true |>.setBool `pp.notation false) do
        pure (← ppExpr v.type).pretty
      let termText ← withOptions (fun o => o.setBool `pp.fullNames true) do
        pure (← ppExpr newProof).pretty
      let j := Json.mkObj [("schema", toJson (1 : Nat)), ("type", toJson typeText),
        ("term", toJson termText), ("localType", toJson localType), ("oldTerm", toJson oldTerm),
        ("unchanged", toJson (sameShape newProof v.value))]
      logInfo m!"LEANDUET_JSON:{j.compress}"
    | _ => throwError "Expected a theorem"

elab "#duet_compare " n:ident m:ident path:str replacement:str : command => do
  liftTermElabM do
    let a ← getConstInfo n.getId
    let b ← getConstInfo m.getId
    unless ← isDefEq a.type b.type do throwError "Candidate declaration type changed"
    match a, b with
    | .thmInfo x, .thmInfo y =>
      let stx ← match Parser.runParserCategory (← getEnv) `term replacement.getString with
        | .ok stx => pure stx
        | .error err => throwError "{err}"
      let (expected, _, _) ← replaceAt x.value ((path.getString.splitOn "/").drop 1) stx
      unless sameShape expected y.value do
        throwError "Re-elaborated export does not preserve the requested proof structure"
      logInfo "LEANDUET_TYPE_AND_SHAPE_MATCH"
    | _, _ => throwError "Expected two theorems"


/-- Traverse a selected occurrence under exactly its original binders. -/
partial def withNodeAt {α : Type} (e : Expr) (path : List String)
    (k : Expr → TermElabM α) : TermElabM α := do
  match path with
  | [] => k e
  | p :: rest =>
    match e with
    | .mdata _ b => withNodeAt b path k
    | .lam n t b bi =>
      unless p == "body" do throwError "Invalid lambda path"
      withLocalDecl n bi t fun x => withNodeAt (b.instantiate1 x) rest k
    | .letE n t v b _ =>
      if p == "value" then withNodeAt v rest k
      else if p == "body" then
        withLetDecl n t v fun x => withNodeAt (b.instantiate1 x) rest k
      else throwError "Invalid let path"
    | .app .. =>
      unless p.startsWith "arg" do throwError "Invalid application path"
      let some i := (String.mk (p.toList.drop 3)).toNat? | throwError "Invalid argument index"
      let args := e.getAppArgs
      unless i < args.size do throwError "Argument index out of bounds"
      withNodeAt args[i]! rest k
    | _ => throwError "Invalid expression path"


/-- Structural names preserve numeric components and dots inside individual
    components; display strings alone do not suffice for serialization. -/
def encodeName : Name → Json
  | .anonymous => Json.arr #[]
  | .str p s => Json.arr #[encodeName p, toJson "str", toJson s]
  | .num p n => Json.arr #[encodeName p, toJson "num", toJson (toString n)]

def encodeLevel : Level → Json
  | .zero => Json.arr #[toJson "zero"]
  | .succ u => Json.arr #[toJson "succ", encodeLevel u]
  | .max u v => Json.arr #[toJson "max", encodeLevel u, encodeLevel v]
  | .imax u v => Json.arr #[toJson "imax", encodeLevel u, encodeLevel v]
  | .param n => Json.arr #[toJson "param", encodeName n]
  | .mvar _ => Json.arr #[toJson "unresolved"]

-- A separate on-demand representation, not the bounded explanatory tree.
-- All kernel constructors are preserved except source metadata; unresolved
-- variables and exhausted budgets are rejected, not represented as proofs.
partial def encodeExpr (e : Expr) (fuel : Nat := 96) (depth : Nat := 0)
    (openHoles : Option (Array (MVarId × String)) := none) :
    StateT Nat MetaM Json := do
  let budget ← get
  if fuel == 0 || budget == 0 then
    throwError "Semantic IR exceeds the structural inspection limit"
  set (budget - 1)
  let next := fuel - 1
  let tag (s : String) (a : Array Json) := Json.arr (#[toJson s] ++ a)
  match e with
  | .bvar i =>
    unless i < depth do throwError "Loose bound variable in IR"
    return tag "bound" #[toJson i]
  | .fvar id =>
    for d in (← getLCtx) do
      if d.fvarId == id then return tag "local" #[toJson d.index]
    throwError "Unknown free variable in IR"
  | .mvar id =>
    match openHoles with
    | none => throwError "Unresolved metavariable in IR"
    | some holes =>
      match holes.find? (fun pair => pair.1 == id) with
      | some (_, key) => return tag "hole" #[toJson key]
      | none => return tag "unresolved" #[]
  | .sort u => return tag "sort" #[encodeLevel u]
  | .const n us => return tag "const" #[encodeName n, Json.arr (us.toArray.map encodeLevel)]
  | .app f a => return tag "app" #[← encodeExpr f next depth openHoles, ← encodeExpr a next depth openHoles]
  | .lam n t b bi =>
    return tag "lambda" #[encodeName n, toJson (binderTag bi), ← encodeExpr t next depth openHoles,
      ← encodeExpr b next (depth + 1) openHoles]
  | .forallE n t b bi =>
    return tag "pi" #[encodeName n, toJson (binderTag bi), ← encodeExpr t next depth openHoles,
      ← encodeExpr b next (depth + 1) openHoles]
  | .letE n t v b nd =>
    return tag "let" #[encodeName n, ← encodeExpr t next depth openHoles, ← encodeExpr v next depth openHoles,
      ← encodeExpr b next (depth + 1) openHoles, toJson nd]
  | .lit (.natVal n) => return tag "nat" #[toJson (toString n)]
  | .lit (.strVal s) => return tag "string" #[toJson s]
  | .mdata _ b => encodeExpr b next depth openHoles
  | .proj n i b => return tag "projection" #[encodeName n, toJson i, ← encodeExpr b next depth openHoles]

def checkedEncode (e : Expr) : StateT Nat MetaM Json := do
  if e.hasMVar || e.hasLevelMVar then
    throwError "Unresolved term or universe metavariable in IR"
  encodeExpr e


/-- Decode only the schema's exact constructors. Slots are resolved against
    the selected local context, never by pretty-printed identifier. -/
def parseDecimal (j : Json) : Except String Nat := do
  let s ← j.getStr?
  let some n := s.toNat? | throw "Invalid decimal natural"
  unless toString n == s do throw "Noncanonical decimal natural"
  return n

def decodeName (j : Json) (fuel : Nat := 96) : Except String Name :=
  match fuel with
  | 0 => throw "Name nesting limit"
  | fuel + 1 => do
    let a ← j.getArr?
    if a.isEmpty then return .anonymous
    unless a.size == 3 do throw "Invalid structural name"
    let p ← decodeName a[0]! fuel
    match ← a[1]!.getStr? with
    | "str" => return .str p (← a[2]!.getStr?)
    | "num" => return .num p (← parseDecimal a[2]!)
    | _ => throw "Unknown name constructor"
termination_by structural fuel

def decodeLevel (j : Json) (fuel : Nat := 96) : Except String Level :=
  match fuel with
  | 0 => throw "Universe nesting limit"
  | fuel + 1 => do
    let a ← j.getArr?
    if a.isEmpty then throw "Missing universe constructor"
    let tag ← a[0]!.getStr?
    match tag, a.size with
    | "zero", 1 => return .zero
    | "succ", 2 => return .succ (← decodeLevel a[1]! fuel)
    | "max", 3 => return .max (← decodeLevel a[1]! fuel) (← decodeLevel a[2]! fuel)
    | "imax", 3 => return .imax (← decodeLevel a[1]! fuel) (← decodeLevel a[2]! fuel)
    | "param", 2 => return .param (← decodeName a[1]!)
    | _, _ => throw "Unknown or unresolved universe constructor"
termination_by structural fuel

def decodeBinder (j : Json) : Except String BinderInfo := do
  match ← j.getStr? with
  | "explicit" => return .default
  | "implicit" => return .implicit
  | "strictImplicit" => return .strictImplicit
  | "instance" => return .instImplicit
  | _ => throw "Unknown binder mode"

partial def decodeExpr (slots : Array (Nat × Expr)) (j : Json)
    (fuel : Nat := 96) (depth : Nat := 0)
    (holes : Array (String × Expr) := #[]) : StateT Nat (Except String) Expr := do
  let budget ← get
  if fuel == 0 || budget == 0 then throw "Semantic IR exceeds decoding limit"
  set (budget - 1)
  let a ← j.getArr?
  if a.isEmpty then throw "Missing expression constructor"
  let tag ← a[0]!.getStr?
  let child (i : Nat) (d : Nat := depth) := decodeExpr slots a[i]! (fuel - 1) d holes
  match tag, a.size with
  | "bound", 2 =>
    let i ← a[1]!.getNat?
    unless i < depth do throw "Loose bound variable in IR"
    return .bvar i
  | "local", 2 =>
    let i ← a[1]!.getNat?
    for (k, v) in slots do
      if k == i then return v
    throw "Unknown local slot in IR"
  | "hole", 2 =>
    let key ← a[1]!.getStr?
    for (id, e) in holes do
      if id == key then return e
    throw "Unknown or unavailable open obligation"
  | "sort", 2 => return .sort (← decodeLevel a[1]!)
  | "const", 3 =>
    let us ← a[2]!.getArr?
    let levels ← us.toList.mapM fun u => decodeLevel u
    return .const (← decodeName a[1]!) levels
  | "app", 3 => return .app (← child 1) (← child 2)
  | "lambda", 5 =>
    return .lam (← decodeName a[1]!) (← child 3) (← child 4 (depth + 1)) (← decodeBinder a[2]!)
  | "pi", 5 =>
    return .forallE (← decodeName a[1]!) (← child 3) (← child 4 (depth + 1)) (← decodeBinder a[2]!)
  | "let", 6 =>
    return .letE (← decodeName a[1]!) (← child 2) (← child 3) (← child 4 (depth + 1)) (← a[5]!.getBool?)
  | "nat", 2 => return .lit (.natVal (← parseDecimal a[1]!))
  | "string", 2 => return .lit (.strVal (← a[1]!.getStr?))
  | "projection", 4 => return .proj (← decodeName a[1]!) (← a[2]!.getNat?) (← child 3)
  | _, _ => throw "Unknown or malformed expression constructor"

def decodeChecked (slots : Array (Nat × Expr)) (j : Json) : MetaM Expr := do
  let (e, _) ← match (decodeExpr slots j).run 12000 with
    | .ok r => pure r
    | .error err => throwError "Semantic IR decode: {err}"
  Lean.Meta.check e
  return e

/-- Verify the actual exported syntax, not merely equality of propositions.
    Re-encoding checks all preserved fields (including names and let flags);
    shape equality independently checks the original term modulo metadata. -/
def roundTripExpr (slots : Array (Nat × Expr)) (original : Expr) (j : Json) :
    StateT Nat MetaM Expr := do
  let decoded ← decodeChecked slots j
  unless sameShape original decoded do throwError "IR round trip changed expression shape"
  let encoded ← checkedEncode decoded
  unless encoded == j do throwError "IR round trip changed encoded fields"
  return decoded


def jsonField (j : Json) (key : String) : MetaM Json :=
  match j.getObjVal? key with
  | .ok v => pure v
  | .error err => throwError "Invalid IR context field: {err}"

def fromDecoded {α : Type} (r : Except String α) : MetaM α :=
  match r with
  | .ok v => pure v
  | .error err => throwError "IR context decode: {err}"

/-- Rebuild the local telescope with fresh free variables. The original slot
    numbers identify declarations only within the serialized judgment. -/
partial def withDecodedContext {α : Type} (entries : List Json)
    (slots : Array (Nat × Expr)) (k : Array (Nat × Expr) → MetaM α) : MetaM α := do
  match entries with
  | [] => k slots
  | entry :: rest =>
    let slot ← fromDecoded (← jsonField entry "slot").getNat?
    if let some (previous, _) := slots.back? then
      unless previous < slot do throwError "IR context slots are not strictly increasing"
    let name ← fromDecoded (decodeName (← jsonField entry "name"))
    let binder ← fromDecoded (decodeBinder (← jsonField entry "binder"))
    let ty ← decodeChecked slots (← jsonField entry "type")
    unless (← whnf (← inferType ty)).isSort do
      throwError "IR declaration is not a type"
    let value ← jsonField entry "value"
    let next (x : Expr) := withDecodedContext rest (slots.push (slot, x)) k
    match value with
    | .null => withLocalDecl name binder ty next
    | _ =>
      let v ← decodeChecked slots value
      unless ← isDefEq (← inferType v) ty do
        throwError "IR let value has the wrong type"
      withLetDecl name ty v next

/-- Check the reconstructed judgment in an empty initial local context.
    Compare both term and type after abstracting old/new variable identities.
    The global environment and universe parameter names remain the same. -/
def checkFreshContext (context : Array Json) (oldSlots : Array (Nat × Expr))
    (original originalType : Expr) (termIR typeIR : Json) : MetaM Unit :=
  withLCtx {} #[] do
    withDecodedContext context.toList #[] fun slots => do
      let term ← decodeChecked slots termIR
      let ty ← decodeChecked slots typeIR
      unless ← isDefEq (← inferType term) ty do
        throwError "Fresh-context judgment has the wrong type"
      let oldVars := oldSlots.map Prod.snd
      let newVars := slots.map Prod.snd
      unless sameShape (original.abstract oldVars) (term.abstract newVars) &&
          sameShape (originalType.abstract oldVars) (ty.abstract newVars) do
        throwError "Fresh-context round trip changed variable binding structure"

def encodeLocalContext : StateT Nat MetaM (Array Json × Array (Nat × Expr)) := do
  let mut context : Array Json := #[]
  let mut slots : Array (Nat × Expr) := #[]
  for d in (← getLCtx) do
    if context.size >= 128 then throwError "IR context exceeds 128 declarations"
    let encodedType ← checkedEncode d.type
    let _ ← roundTripExpr slots d.type encodedType
    let value ← match d.value? with
      | some v => do
        let j ← checkedEncode v
        let _ ← roundTripExpr slots v j
        pure j
      | none => pure Json.null
    context := context.push (Json.mkObj [
      ("slot", toJson d.index), ("name", encodeName d.userName), ("display", toJson d.userName.toString),
      ("binder", toJson (binderTag d.binderInfo)), ("internal", toJson d.isImplementationDetail),
      ("type", encodedType), ("value", value)])
    slots := slots.push (d.index, mkFVar d.fvarId)
  return (context, slots)

def encodeJudgment (e ty : Expr) (proposed : Option Expr) : StateT Nat MetaM Json := do
  let (context, slots) ← encodeLocalContext
  let formula ← match proposed with
    | none => pure Json.null
    | some p => do
      let equal ← isDefEq p ty
      let j ← checkedEncode p
      let _ ← roundTripExpr slots p j
      pure (Json.mkObj [("term", j),
        ("display", toJson (← ppExpr p).pretty), ("matchesGoal", toJson equal)])
  let proof ← isProp ty
  let proposition ← isProp e
  let kind := if proof then "proof" else if proposition then "proposition" else "expression"
  let termIR ← checkedEncode e
  let typeIR ← checkedEncode ty
  let decoded ← roundTripExpr slots e termIR
  let decodedType ← roundTripExpr slots ty typeIR
  unless ← isDefEq (← inferType decoded) decodedType do
    throwError "Decoded judgment is not well typed"
  checkFreshContext context slots e ty termIR typeIR
  return Json.mkObj [("context", Json.arr context), ("term", termIR),
    ("type", typeIR), ("kind", toJson kind), ("formula", formula),
    ("roundTrip", Json.mkObj [("checked", toJson true), ("shapePreserved", toJson true),
      ("encodingPreserved", toJson true), ("typeDefEq", toJson true),
      ("freshContextChecked", toJson true),
      ("mode", toJson "same-environment-fresh-context")]),
    ("termDisplay", toJson (← ppExpr e).pretty), ("typeDisplay", toJson (← ppExpr ty).pretty)]

def elaborateProposition (input : String) : TermElabM Expr := do
  let stx ← match Parser.runParserCategory (← getEnv) `term input with
    | .ok stx => pure stx
    | .error err => throwError "{err}"
  let p ← Term.elabTermEnsuringType stx (some (mkSort Level.zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let p ← instantiateMVars p
  if p.hasMVar || p.hasLevelMVar then throwError "Formula contains unresolved type information"
  Lean.Meta.check p
  return p

elab "#duet_ir " n:ident path:str formula:str : command => do
  liftTermElabM do
    let ci ← getConstInfo n.getId
    match ci with
    | .thmInfo v =>
      let parts := path.getString.splitOn "/"
      unless parts.head? == some "root" do throwError "Invalid root path"
      let result ← withNodeAt v.value (parts.drop 1) fun e => do
        let ty ← inferType e
        let proposed ← if formula.getString.isEmpty then pure none
          else some <$> elaborateProposition formula.getString
        let (judgment, _) ← (encodeJudgment e ty proposed).run 12000
        pure (Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.kernel-judgment"),
          ("declaration", encodeName n.getId), ("path", toJson path.getString),
          ("universes", Json.arr (v.levelParams.toArray.map encodeName)), ("judgment", judgment)])
      logInfo m!"LEANDUET_JSON:{result.compress}"
    | _ => throwError "Expected a theorem"


/-- Close a selected proof over its dependency-closed telescope. Local
    definitions remain lets, not unconstrained parameters. This is an
    abstraction of an existing proof, not discovery of a stronger theorem. -/
def abstractProof (e : Expr) : MetaM (Expr × Expr × Array LocalDecl) := do
  let goal ← inferType e
  unless ← isProp goal do throwError "Abstraction requires a proof of a proposition"
  let (locals, needed) ← referencedContext goal e
  let deps := locals.filter (fun d => needed.contains d.fvarId)
  if deps.size > 128 then throwError "Abstraction context exceeds 128 declarations"
  let mut term := e
  let mut statement := goal
  for d in deps.reverse do
    let x := mkFVar d.fvarId
    let body := term.abstract #[x]
    let target := statement.abstract #[x]
    match d.value? with
    | some v =>
      term := .letE d.userName d.type v body false
      statement := .letE d.userName d.type v target false
    | none =>
      term := .lam d.userName d.type body d.binderInfo
      statement := .forallE d.userName d.type target d.binderInfo
  if term.hasFVar || statement.hasFVar || term.hasLooseBVars || statement.hasLooseBVars ||
      term.hasMVar || statement.hasMVar || term.hasLevelMVar || statement.hasLevelMVar then
    throwError "Abstraction did not produce a closed judgment"
  withLCtx {} #[] do
    Lean.Meta.check statement
    Lean.Meta.check term
    unless ← isProp statement do throwError "Abstracted statement is not a proposition"
    unless ← isDefEq (← inferType term) statement do
      throwError "Abstracted proof has the wrong type"
  -- Reopen the exact binders (including let-bound identities). This is an
  -- occurrence-level check, stronger than comparing proof types alone.
  let mut opened := term
  let mut openedType := statement
  for d in deps do
    let x := mkFVar d.fvarId
    match opened, openedType, d.value? with
    | .lam _ _ b _, .forallE _ _ q _, none =>
      opened := b.instantiate1 x
      openedType := q.instantiate1 x
    | .letE _ _ _ b _, .letE _ _ _ q _, some _ =>
      opened := b.instantiate1 x
      openedType := q.instantiate1 x
    | _, _, _ => throwError "Abstraction telescope does not reopen"
  unless sameShape opened e && sameShape openedType goal do
    throwError "Abstraction changed the selected proof occurrence"
  return (term, statement, deps)

elab "#duet_abstract " n:ident path:str : command => do
  liftTermElabM do
    let ci ← getConstInfo n.getId
    match ci with
    | .thmInfo v =>
      let parts := path.getString.splitOn "/"
      unless parts.head? == some "root" do throwError "Invalid root path"
      let result ← withNodeAt v.value (parts.drop 1) fun e => do
        let (term, statement, deps) ← abstractProof e
        if mentions term n.getId || mentions statement n.getId || mentions term `sorryAx then
          throwError "Abstraction relies on the original theorem or an incomplete proof"
        let typeText ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true |>.setBool `pp.piBinderTypes true |>.setBool `pp.explicit true |>.setBool `pp.notation false |>.setBool `pp.universes true |>.setBool `pp.coercions true |>.setBool `pp.proofs true |>.setBool `pp.numericTypes true) do
          pure (← ppExpr statement).pretty
        let termText ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true |>.setBool `pp.piBinderTypes true |>.setBool `pp.explicit true |>.setBool `pp.notation false |>.setBool `pp.universes true |>.setBool `pp.coercions true |>.setBool `pp.proofs true |>.setBool `pp.numericTypes true) do
          pure (← ppExpr term).pretty
        let ctx := deps.map fun d => Json.mkObj [("slot", toJson d.index),
          ("name", toJson d.userName.toString), ("isLet", toJson d.value?.isSome),
          ("internal", toJson d.isImplementationDetail)]
        return Json.mkObj [("schema", toJson (1 : Nat)), ("type", toJson typeText),
          ("term", toJson termText), ("parameters", Json.arr ctx),
          ("universes", toJson (v.levelParams.map Name.toString)),
          ("closedChecked", toJson true), ("reopenedShape", toJson true)]
      logInfo m!"LEANDUET_JSON:{result.compress}"
    | _ => throwError "Expected a theorem"

elab "#duet_compare_abstraction " n:ident m:ident path:str : command => do
  liftTermElabM do
    match ← getConstInfo n.getId, ← getConstInfo m.getId with
    | .thmInfo v, .thmInfo candidate =>
      let parts := path.getString.splitOn "/"
      unless parts.head? == some "root" do throwError "Invalid root path"
      withNodeAt v.value (parts.drop 1) fun e => do
        let (term, statement, _) ← abstractProof e
        unless ← isDefEq candidate.type statement do throwError "Abstracted theorem type changed on export"
        unless sameShape term candidate.value do
          throwError "Abstracted theorem proof changed on export\nExpected: {repr (shape term)}\nActual: {repr (shape candidate.value)}"
        logInfo "LEANDUET_ABSTRACTION_MATCH"
    | _, _ => throwError "Expected two theorems"


/-- Rebuild a single path using an Expr produced in that exact scope.
    Unlike textual replacement, this never resolves arguments by names. -/
partial def replaceExprAt (e : Expr) (path : List String)
    (k : Expr → MetaM Expr) : MetaM Expr := do
  match path with
  | [] =>
    let new ← k e
    Lean.Meta.check new
    unless ← isDefEq (← inferType e) (← inferType new) do
      throwError "Refactoring changed the local type"
    return new
  | p :: rest =>
    match e with
    | .mdata md b => return .mdata md (← replaceExprAt b path k)
    | .lam n t b bi =>
      unless p == "body" do throwError "Invalid lambda path"
      withLocalDecl n bi t fun x => do
        let b' ← replaceExprAt (b.instantiate1 x) rest k
        return .lam n t (b'.abstract #[x]) bi
    | .letE n t v b nd =>
      if p == "value" then
        return .letE n t (← replaceExprAt v rest k) b nd
      else if p == "body" then
        withLetDecl n t v fun x => do
          let b' ← replaceExprAt (b.instantiate1 x) rest k
          return .letE n t v (b'.abstract #[x]) nd
      else throwError "Invalid let path"
    | .app .. =>
      unless p.startsWith "arg" do throwError "Invalid application path"
      let some i := (String.mk (p.toList.drop 3)).toNat? | throwError "Invalid argument index"
      let args := e.getAppArgs
      unless i < args.size do throwError "Argument index out of bounds"
      let v ← replaceExprAt args[i]! rest k
      return mkAppN e.getAppFn (args.set! i v)
    | _ => throwError "Invalid expression path"

/-- Build the exact lemma call using local-variable identities. Check its
    actual definition against the abstraction; theorem proof irrelevance
    is insufficient for this purpose. -/
def factorProof (original : Expr) (path : List String) (lemmaName : Name) :
    MetaM Expr := do
  let ci ← getConstInfo lemmaName
  let .thmInfo auxiliary := ci | throwError "Expected an extracted theorem"
  unless auxiliary.levelParams.isEmpty do throwError "Polymorphic factoring is not supported yet"
  replaceExprAt original path fun e => do
    let (t, statement, deps) ← abstractProof e
    unless ← isDefEq auxiliary.type statement do throwError "Extracted lemma statement mismatch"
    unless sameShape t auxiliary.value do throwError "Extracted lemma proof mismatch"
    -- A local definition is preserved as a let in the extracted theorem,
    -- so it is not an argument to the lemma.
    let args := (deps.filter (fun d => d.value?.isNone)).map (fun d => mkFVar d.fvarId)
    let call := mkAppN (mkConst lemmaName) args
    Lean.Meta.check call
    unless ← isDefEq (← inferType call) (← inferType e) do
      throwError "Extracted lemma application has the wrong dependent type"
    return call

elab "#duet_factor " n:ident auxiliary:ident path:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    unless v.levelParams.isEmpty do throwError "Polymorphic factoring is not supported yet"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let proof ← factorProof v.value (parts.drop 1) auxiliary.getId
    Lean.Meta.check proof
    unless ← isDefEq (← inferType proof) v.type do throwError "Factored proof changes theorem type"
    if mentions proof n.getId || mentions proof `sorryAx then throwError "Invalid factored proof"
    let typeText ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true |>.setBool `pp.piBinderTypes true |>.setBool `pp.explicit true |>.setBool `pp.notation false |>.setBool `pp.universes true |>.setBool `pp.coercions true |>.setBool `pp.proofs true |>.setBool `pp.numericTypes true) do
      pure (← ppExpr v.type).pretty
    let termText ← withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true |>.setBool `pp.piBinderTypes true |>.setBool `pp.explicit true |>.setBool `pp.notation false |>.setBool `pp.universes true |>.setBool `pp.coercions true |>.setBool `pp.proofs true |>.setBool `pp.numericTypes true) do
      pure (← ppExpr proof).pretty
    logInfo m!"LEANDUET_JSON:{(Json.mkObj [("type", toJson typeText), ("term", toJson termText)]).compress}"

elab "#duet_compare_factor " n:ident m:ident auxiliary:ident path:str : command => do
  liftTermElabM do
    match ← getConstInfo n.getId, ← getConstInfo m.getId with
    | .thmInfo v, .thmInfo candidate =>
      let parts := path.getString.splitOn "/"
      unless parts.head? == some "root" do throwError "Invalid root path"
      let expected ← factorProof v.value (parts.drop 1) auxiliary.getId
      unless ← isDefEq v.type candidate.type do throwError "Factored export changed the statement"
      unless sameShape expected candidate.value do
        throwError "Factored export changed the proof complement or call\nExpected: {repr (shape expected)}\nActual: {repr (shape candidate.value)}"
      logInfo "LEANDUET_FACTOR_MATCH"
    | _, _ => throwError "Expected two theorems"

def finishCandidate (goal : Expr) (expected : Expr) (forbidden : Name)
    (label : String) (required : List FVarId) : MetaM (Option Json) := do
  let p ← instantiateMVars goal
  if p.hasMVar || p.hasLevelMVar || mentions p forbidden || mentions p `sorryAx then
    return none
  unless required.all (fun id => p.containsFVar id) do return none
  Lean.Meta.check p
  unless ← isDefEq (← inferType p) expected do return none
  let term ← withOptions (fun o => o.setBool `pp.fullNames true) do
    pure (← ppExpr p).pretty
  return some (Json.mkObj [("rule", toJson label), ("term", toJson term),
    ("type", toJson (← ppExpr expected).pretty)])

/-- Each attempt starts with a fresh metavariable and rolls back all assignments.
    The imported declaration index is Lean's own, including Mathlib when imported. -/
def findProofs (goalType : Expr) (forbidden : Name) (only : String) (required : List FVarId) : MetaM (Array Json) := do
  let saved ← getMCtx
  let mut results : Array Json := #[]
  if only.isEmpty then
    let localResult ← observing? do
      let goal ← mkFreshExprMVar goalType
      let remaining ← LibrarySearch.solveByElim (required.map mkFVar) false [goal.mvarId!] 4
      unless remaining.isEmpty do throwError "Unsolved premises"
      finishCandidate goal goalType forbidden "local elimination" required
    setMCtx saved
    if let some (some j) := localResult then results := results.push j
  let candidates ← if only.isEmpty then
    LibrarySearch.libSearchFindDecls goalType
  else
    let n := only.toName
    if (← getEnv).contains n then
      pure #[(n, LibrarySearch.DeclMod.none), (n, .mp), (n, .mpr)]
    else pure #[]
  let mut attempts := 0
  for (n, direction) in candidates do
    if results.size >= 6 || attempts >= 48 then break
    if !forbidden.isPrefixOf n && n != `sorryAx then
      attempts := attempts + 1
      let found ← observing? do
        let goal ← mkFreshExprMVar goalType
        let rule ← LibrarySearch.mkLibrarySearchLemma n direction
        let pending ← goal.mvarId!.apply rule
        let partialProof ← instantiateMVars goal
        let missing := required.filter (fun id => !partialProof.containsFVar id)
        let remaining ← LibrarySearch.solveByElim (missing.map mkFVar) false pending 4
        unless remaining.isEmpty do throwError "Unsolved premises"
        let label := n.toString ++ (match direction with
          | .none => ""
          | .mp => " (forward)"
          | .mpr => " (backward)")
        finishCandidate goal goalType forbidden label required
      setMCtx saved
      if let some (some j) := found then
        unless results.contains j do results := results.push j
  return results

def resolveRequired (names : String) : MetaM (List FVarId) := do
  if names.isEmpty then return []
  let mut resolved := []
  for name in names.splitOn "," do
    let mut ids : Array FVarId := #[]
    for d in (← getLCtx) do
      if !d.isImplementationDetail && d.userName.toString == name then
        ids := ids.push d.fvarId
    unless ids.size == 1 do throwError "Unknown or ambiguous local premise: {name}"
    resolved := ids[0]! :: resolved
  return resolved.reverse

elab "#duet_search " n:ident path:str rule:str required:str formula:str : command => do
  liftTermElabM do
    let ci ← getConstInfo n.getId
    match ci with
    | .thmInfo v =>
      let parts := path.getString.splitOn "/"
      unless parts.head? == some "root" do throwError "Invalid root path"
      let j ← withNodeAt v.value (parts.drop 1) fun e => do
        let goal ← inferType e
        unless ← isProp goal do throwError "Search requires a proposition"
        if !formula.getString.isEmpty then
          let proposed ← elaborateProposition formula.getString
          unless ← isDefEq proposed goal do
            throwError "Formula does not match the selected proposition"
        let premises ← resolveRequired required.getString
        let candidates ← findProofs goal n.getId rule.getString premises
        pure (Json.mkObj [("schema", toJson (1 : Nat)),
          ("goal", toJson (← ppExpr goal).pretty), ("candidates", Json.arr candidates)])
      logInfo m!"LEANDUET_JSON:{j.compress}"
    | _ => throwError "Expected a theorem"


/-- Test several interpretations in the same selected scope, restoring the
    elaboration state between alternatives. Acceptance is local only. -/
elab "#duet_interpret " n:ident path:str payload:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let rows ← fromDecoded ((← fromDecoded (Json.parse payload.getString)).getArr?)
    unless rows.size > 0 && rows.size ≤ 8 do throwError "Expected 1–8 interpretations"
    let result ← withNodeAt v.value (parts.drop 1) fun e => do
      let goal ← inferType e
      unless ← isProp goal do throwError "Interpretation requires a proof goal"
      let mut output : Array Json := #[]
      for i in [:rows.size] do
        let row := rows[i]!
        let formula ← fromDecoded (← jsonField row "formula").getStr?
        let rule ← fromDecoded (← jsonField row "rule").getStr?
        let required ← fromDecoded (← jsonField row "required").getStr?
        let term ← fromDecoded (← jsonField row "term").getStr?
        let saved ← Term.saveState
        let attempt ← observing? do
          if !formula.isEmpty then
            let p ← elaborateProposition formula
            unless ← isDefEq p goal do throwError "Formula does not match goal"
          let premises ← resolveRequired required
          if term.isEmpty then
            findProofs goal n.getId rule premises
          else
            let stx ← fromDecoded (Parser.runParserCategory (← getEnv) `term term)
            let p ← Term.elabTermEnsuringType stx (some goal)
            Term.synthesizeSyntheticMVarsNoPostponing
            let p ← instantiateMVars p
            if p.hasMVar || p.hasLevelMVar || mentions p n.getId || mentions p `sorryAx then
              throwError "Unresolved or invalid proof"
            unless premises.all (fun id => p.containsFVar id) do
              throwError "Required premise not used"
            Lean.Meta.check p
            unless ← isDefEq (← inferType p) goal do throwError "Wrong local type"
            return #[Json.mkObj [("rule",toJson "explicit term"),("term",toJson term),
              ("type",toJson (← ppExpr goal).pretty)]]
        saved.restore true
        let candidates := attempt.getD #[]
        let status := if attempt.isNone then "rejected" else if candidates.isEmpty then "not-found" else "locally-checked"
        output := output.push (Json.mkObj [("index",toJson i),("status",toJson status),("candidates",Json.arr candidates)])
      return Json.mkObj [("goal",toJson (← ppExpr goal).pretty),("interpretations",Json.arr output)]
    logInfo m!"LEANDUET_JSON:{result.compress}"

-- A signature inventory is a view of the loaded mathematical environment,
-- not a table of hand-authored formula patterns or a theorem search.
def declarationSignature (n : Name) : MetaM Json := do
  let some ci := (← getEnv).find? n |
    return Json.mkObj [("name", toJson n.toString), ("status", toJson "missing")]
  let term := mkConst n (ci.levelParams.map Level.param)
  let (judgment, _) ← (encodeJudgment term ci.type none).run 12000
  let (roles, resultDisplay, resultIsProp) ← forallTelescope ci.type fun xs result => do
    if xs.size > 128 then throwError "Declaration telescope exceeds 128 binders"
    let mut roles := #[]
    for i in [:xs.size] do
      let d ← xs[i]!.fvarId!.getDecl
      let role ← if d.binderInfo == .instImplicit then pure "instance"
        else if ← isProp d.type then pure "proof"
        else if (← whnf d.type).isSort then pure "type"
        else pure "object"
      roles := roles.push (Json.mkObj [
        ("index", toJson i), ("name", encodeName d.userName),
        ("binder", toJson (binderTag d.binderInfo)), ("role", toJson role),
        ("typeDisplay", toJson (← ppExpr d.type).pretty)])
    return (roles, (← ppExpr result).pretty, ← isProp result)
  let signature := Json.mkObj [
    ("schema", toJson (1 : Nat)), ("format", toJson "leanduet.kernel-judgment"),
    ("declaration", encodeName n), ("path", toJson "signature"),
    ("universes", Json.arr (ci.levelParams.toArray.map encodeName)), ("judgment", judgment)]
  return Json.mkObj [
    ("name", toJson n.toString), ("status", toJson "checked-signature"),
    ("signature", signature), ("binders", Json.arr roles),
    ("resultDisplay", toJson resultDisplay), ("resultIsProp", toJson resultIsProp)]

elab "#duet_signatures " names:str : command => do
  liftTermElabM do
    let requested := names.getString.splitOn ","
    unless !requested.isEmpty && requested.length ≤ 16 do
      throwError "Request one to sixteen exact declaration names"
    let mut entries := #[]
    for name in requested do
      entries := entries.push (← declarationSignature name.toName)
    let output := Json.mkObj [("schema", toJson (1 : Nat)),
      ("format", toJson "leanduet.declaration-signatures"), ("entries", Json.arr entries)]
    logInfo m!"LEANDUET_JSON:{output.compress}"

/-- Check a simultaneous context morphism in the live target telescope.
    The source telescope is validated by the caller in a fresh context.
    This operation checks images, not a proof or an open application. -/
def checkContextSubstitution (declarations assignments : Array Json) : MetaM (Array (Nat × Expr)) := do
  unless declarations.size == assignments.size && declarations.size ≤ 128 do
    throwError "Invalid substitution telescope"
  let mut targetSlots : Array (Nat × Expr) := #[]
  for d in (← getLCtx) do
    targetSlots := targetSlots.push (d.index, mkFVar d.fvarId)
  let mut images : Array (Nat × Expr) := #[]
  for i in [:declarations.size] do
    let decl := declarations[i]!
    let assignment := assignments[i]!
    let slot ← fromDecoded (← jsonField decl "slot").getNat?
    let fromSlot ← fromDecoded (← jsonField assignment "from").getNat?
    unless slot == fromSlot do throwError "Substitution order mismatch"
    let expected ← decodeChecked images (← jsonField decl "type")
    let image ← decodeChecked targetSlots (← jsonField assignment "term")
    unless ← isDefEq (← inferType image) expected do
      throwError "Ill-typed dependent substitution image at slot {slot}"
    let value ← jsonField decl "value"
    if value != Json.null then
      let expectedValue ← decodeChecked images value
      unless ← isDefEq image expectedValue do
        throwError "Substitution does not preserve local definition at slot {slot}"
    images := images.push (slot, image)
  return images

def checkProofSubstitution (plan : Json) : MetaM Expr := do
  let source ← jsonField plan "source"
  let declarations ← fromDecoded (← jsonField source "context").getArr?
  let assignments ← fromDecoded (← jsonField plan "assignments").getArr?
  unless declarations.size == assignments.size && declarations.size ≤ 128 do
    throwError "Invalid substitution telescope"
  let sourceTerm ← jsonField source "term"
  let sourceType ← jsonField source "type"
  -- Establish that the source really is a well-typed open proof.
  let (originalTerm, originalType, sourceSlots) ← withLCtx {} #[] do
    withDecodedContext declarations.toList #[] fun slots => do
      let d ← decodeChecked slots sourceTerm
      let p ← decodeChecked slots sourceType
      unless (← isProp p) && (← isDefEq (← inferType d) p) do
        throwError "Invalid source proof judgment"
      pure (d, p, slots)
  let images ← checkContextSubstitution declarations assignments
  -- Reference implementation: Lean's capture-avoiding native substitution.
  let oldVars := sourceSlots.map Prod.snd
  let newTerms := images.map Prod.snd
  let p := originalTerm.replaceFVars oldVars newTerms
  let ty := originalType.replaceFVars oldVars newTerms
  Lean.Meta.check p
  Lean.Meta.check ty
  unless (← isProp ty) && (← isDefEq (← inferType p) ty) do
    throwError "Substituted proof has the wrong type"
  let (termIR, _) ← (checkedEncode p).run 12000
  let (typeIR, _) ← (checkedEncode ty).run 12000
  unless termIR == (← jsonField plan "term") && typeIR == (← jsonField plan "type") do
    throwError "Substitution changed the native expression structure"
  return p

/-- Validate only the context morphism of an open application plan. Open
    terms are deliberately not decoded as checked proofs. -/
elab "#duet_check_open_context " n:ident path:str payload:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let plan ← fromDecoded (Json.parse payload.getString)
    let declarations ← fromDecoded (← jsonField plan "sourceContext").getArr?
    let assignments ← fromDecoded (← jsonField plan "assignments").getArr?
    unless declarations.size == assignments.size && declarations.size ≤ 128 do
      throwError "Invalid substitution telescope"
    let result ← withNodeAt v.value (parts.drop 1) fun _ => do
      let ((targetContext, _), _) ← encodeLocalContext.run 12000
      unless Json.arr targetContext == (← jsonField plan "targetContext") do
        throwError "Stale target context"
      withLCtx {} #[] do
        withDecodedContext declarations.toList #[] fun _ => pure ()
      let _ ← checkContextSubstitution declarations assignments
      return Json.mkObj [("schema", toJson (1 : Nat)),
        ("format", toJson "leanduet.open-context-check"),
        ("status", toJson "context-checked"), ("proofChecked", toJson false)]
    logInfo m!"LEANDUET_JSON:{result.compress}"

/-- Decode only explicitly named, already rebuilt holes. The checked decoder
    still has no hole mapping and therefore rejects all open syntax. -/
def decodeOpen (slots : Array (Nat × Expr)) (holes : Array (String × Expr)) (j : Json) : MetaM Expr := do
  let (e, _) ← fromDecoded ((decodeExpr slots j 96 0 holes).run 12000)
  Lean.Meta.check e
  return e

/-- Rebuild a single transported occurrence context. These metavariables are
    fresh, session-local representatives, not globally shared solutions of H
    in its original creation telescope. No proof is returned or assigned. -/
-- Inspect explicit hole references before applying solutions; a solved
-- dependency no longer appears as a native metavariable.
partial def openHoleKeys (j : Json) : Array String :=
  match j.getArr? with
  | .error _ => #[]
  | .ok a =>
    if a.size == 2 && a[0]! == toJson "hole" then
      match a[1]!.getStr? with
      | .ok key => #[key]
      | .error _ => #[]
    else
      a.foldl (fun acc child =>
        (openHoleKeys child).foldl (fun xs key => if xs.contains key then xs else xs.push key) acc) #[]

def rebuildOpenOccurrence (plan : Json) : MetaM Json := do
  let declarations ← fromDecoded (← jsonField plan "sourceContext").getArr?
  let assignments ← fromDecoded (← jsonField plan "assignments").getArr?
  let occurrences ← fromDecoded (← jsonField plan "occurrences").getArr?
  unless occurrences.size > 0 && occurrences.size ≤ 128 do throwError "Expected named open obligations"
  let ((targetContext, targetSlots), _) ← encodeLocalContext.run 12000
  unless Json.arr targetContext == (← jsonField plan "targetContext") do throwError "Stale target context"
  let images ← checkContextSubstitution declarations assignments
  let solutions ← match plan.getObjVal? "solutions" with
    | .ok data => fromDecoded data.getArr?
    | .error _ => pure #[]
  unless solutions.size ≤ occurrences.size do throwError "Too many solutions"
  -- Check the abstract solution in its creation telescope, before a possibly
  -- non-injective substitution specializes the types in the target.
  let saved ← Meta.saveState
  withLCtx {} #[] do
    withDecodedContext declarations.toList #[] fun slots => do
      let mut sourceHoles : Array (String × Expr) := #[]
      for row in occurrences do
        let key ← fromDecoded (← jsonField row "id").getStr?
        let ty ← decodeOpen slots sourceHoles (← jsonField row "creationType")
        let mut selected : Option Json := none
        for solution in solutions do
          if (← jsonField solution "id") == toJson key then selected := some solution
        let e ← match selected with
          | some solution => do
            if ty.hasMVar || ty.hasLevelMVar then throwError "Source solution depends on an unresolved type"
            let e ← decodeChecked slots (← jsonField solution "sourceTerm")
            unless ← isDefEq (← inferType e) ty do throwError "Ill-typed solution in creation context"
            pure e
          | none => mkFreshExprMVar ty .syntheticOpaque
        sourceHoles := sourceHoles.push (key, e)
      let e ← decodeOpen slots sourceHoles (← jsonField plan "sourceTerm")
      let ty ← decodeOpen slots sourceHoles (← jsonField plan "sourceType")
      unless ← isDefEq (← inferType e) ty do throwError "Wrong open source type"
  saved.restore
  let mut applied : Array String := #[]
  let mut holes : Array (String × Expr) := #[]
  let mut ids : Array (MVarId × String) := #[]
  for row in occurrences do
    let key ← fromDecoded (← jsonField row "id").getStr?
    unless !key.isEmpty && key.length ≤ 160 && !(holes.any fun h => h.1 == key) do
      throwError "Invalid or duplicate obligation identity"
    unless (← jsonField row "creationContext") == Json.arr declarations &&
        (← jsonField row "substitution") == Json.arr assignments do
      throwError "Inconsistent obligation occurrence context"
    let ty ← decodeOpen images holes (← jsonField row "creationType")
    let targetTy ← decodeOpen targetSlots holes (← jsonField row "expectedType")
    unless sameShape ty targetTy do throwError "Transported expected type changed structure"
    unless (← whnf (← inferType ty)).isSort do throwError "Obligation expected type is not a type"
    let deps ← fromDecoded (← jsonField row "requires").getArr?
    let actual := openHoleKeys (← jsonField row "creationType")
    let actual := actual.map toJson
    unless deps.size == actual.size && deps.all (fun d => actual.contains d) &&
        actual.all (fun d => deps.contains d) do throwError "Obligation dependency mismatch"
    let mut matching : Array Json := #[]
    for solution in solutions do
      if (← jsonField solution "id") == toJson key then matching := matching.push solution
    if matching.size > 1 then throwError "Duplicate solution"
    if let some solution := matching[0]? then
      if ty.hasMVar || ty.hasLevelMVar then throwError "Solution depends on unresolved type"
      let source ← decodeChecked images (← jsonField solution "sourceTerm")
      let target ← decodeChecked targetSlots (← jsonField solution "targetTerm")
      unless sameShape source target do throwError "Solution transport changed structure"
      unless ← isDefEq (← inferType target) ty do throwError "Solution has the wrong expected type"
      holes := holes.push (key, target)
      applied := applied.push key
    else
      let h ← mkFreshExprMVar ty .syntheticOpaque
      holes := holes.push (key, h)
      ids := ids.push (h.mvarId!, key)
  unless applied.size == solutions.size do throwError "Unknown solution identity"
  let term ← decodeOpen targetSlots holes (← jsonField plan "term")
  let ty ← decodeOpen targetSlots holes (← jsonField plan "type")
  let sourceTerm ← decodeOpen images holes (← jsonField plan "sourceTerm")
  let sourceType ← decodeOpen images holes (← jsonField plan "sourceType")
  unless sameShape term sourceTerm && sameShape ty sourceType do
    throwError "Transported open application changed structure"
  unless ← isDefEq (← inferType term) ty do throwError "Open application has the wrong type"
  let used := (term.collectMVars {}).result
  for (id, _) in ids do
    if ← id.isAssigned then throwError "Open validation assigned an explicit obligation"
    unless used.contains id do throwError "Detached open obligation"
  let (encodedTerm, _) ← (encodeExpr term 96 0 (some ids)).run 12000
  let (encodedType, _) ← (encodeExpr ty 96 0 (some ids)).run 12000
  let expectedTerm ← if solutions.isEmpty then jsonField plan "term" else jsonField plan "resolvedTerm"
  let expectedType ← if solutions.isEmpty then jsonField plan "type" else jsonField plan "resolvedType"
  unless encodedTerm == expectedTerm && encodedType == expectedType do
    throwError "Open expression round trip changed syntax"
  return Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.open-occurrence-check"),
    ("status", toJson (if ids.isEmpty then "closed-term-checked" else "open-checked")), ("proofChecked", toJson false),
    ("holes", toJson (ids.map Prod.snd)), ("term", encodedTerm), ("type", encodedType)]

elab "#duet_rebuild_open_occurrence " n:ident path:str payload:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let plan ← fromDecoded (Json.parse payload.getString)
    let result ← withNodeAt v.value (parts.drop 1) fun _ => do
      let saved ← Meta.saveState
      let result ← rebuildOpenOccurrence plan
      saved.restore
      pure result
    logInfo m!"LEANDUET_JSON:{result.compress}"

/-- Apply an exact environment declaration to selected local slots. Lean
    solves dependent type/universe constraints; only instances are searched. -/
def declarationApplicationRoles (n : Name) (requireProof : Bool := true) : MetaM (Array String) := do
  let ci ← getConstInfo n
  forallTelescope ci.type fun xs result => do
    if requireProof then
      unless ← isProp result do throwError "Expected a proposition-valued declaration"
    else if ← isProp result then
      throwError "Expected an object-valued declaration"
    let mut roles : Array String := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let role ← if d.binderInfo == .instImplicit then pure "instance"
        else if ← isProp d.type then pure "proof"
        else pure "infer"
      roles := roles.push role
    return roles

def buildDeclarationApplicationCore (n forbidden : Name) (rows : Array Json) (goal : Option Expr)
    (allowHoles : Bool) (requireProof : Bool) (stageSelectedProofs : Bool) : MetaM (Expr × Array (Nat × Expr)) := do
  if forbidden.isPrefixOf n || n == `sorryAx then
    throwError "Circular or invalid rule"
  let roles ← declarationApplicationRoles n requireProof
  unless rows.size == roles.size && rows.size ≤ 128 do throwError "Wrong telescope arity"
  let mut term ← mkConstWithFreshMVarLevels n
  let mut ty ← inferType term
  let mut instances : Array (Expr × Expr) := #[]
  let mut holes : Array (Nat × Expr) := #[]
  let mut deferredProofs : Array (Expr × Expr × Expr) := #[]
  for i in [:rows.size] do
    let row := rows[i]!
    let kind ← fromDecoded (← jsonField row "kind").getStr?
    let .forallE _ domain body _ := ty | throwError "Declaration telescope changed"
    let arg ← if kind == "local" then do
      let slot ← fromDecoded (← jsonField row "slot").getNat?
      let expectedType ← jsonField row "type"
      let expectedName ← jsonField row "name"
      let mut found : Option Expr := none
      for d in (← getLCtx) do
        if d.index == slot && !d.isImplementationDetail && d.value?.isNone then
          let (encoded, _) ← (checkedEncode d.type).run 12000
          unless encoded == expectedType && encodeName d.userName == expectedName do
            throwError "Stale local declaration"
          found := some (mkFVar d.fvarId)
      let some x := found | throwError "Unknown or unavailable local slot"
      if roles[i]! == "proof" && (!requireProof || stageSelectedProofs) then
        -- Expected-result constraints may determine a dependent predicate
        -- that the proof type alone does not determine uniquely. Retain the
        -- selected evidence rigidly until the result and instances constrain it.
        let placeholder ← mkFreshExprMVar domain .syntheticOpaque
        deferredProofs := deferredProofs.push (placeholder, x, domain)
        pure placeholder
      else
        unless ← isDefEq (← inferType x) domain do throwError "Local argument has wrong dependent type"
        pure x
    else if kind == "proof" && roles[i]! == "proof" then do
      -- A recursively constructed proof is an explicit argument, not a
      -- request to search. Decode in the live context and check its type.
      let mut slots : Array (Nat × Expr) := #[]
      for d in (← getLCtx) do
        slots := slots.push (d.index, mkFVar d.fvarId)
      let p ← match row.getObjVal? "substitution" with
        | .ok plan => checkProofSubstitution plan
        | .error _ => decodeChecked slots (← jsonField row "term")
      let (proofIR, _) ← (checkedEncode p).run 12000
      unless proofIR == (← jsonField row "term") do throwError "Subproof plan term mismatch"
      let actualType ← inferType p
      let (actualJudgment, _) ← (encodeJudgment p actualType none).run 12000
      unless (← jsonField actualJudgment "context") == (← jsonField row "context") do
        throwError "Stale subproof target context"
      if stageSelectedProofs then
        -- The same staging applies to recursively checked evidence, not just
        -- a local hypothesis. The native telescope remains the source of types.
        let placeholder ← mkFreshExprMVar domain .syntheticOpaque
        deferredProofs := deferredProofs.push (placeholder, p, domain)
        pure placeholder
      else
        unless ← isDefEq actualType domain do
          throwError "Subproof has the wrong dependent type"
        pure p
    else if kind == "hole" && roles[i]! == "proof" && allowHoles then do
      -- An explicitly missing proof must remain an obligation, not be searched.
      let h ← mkFreshExprMVar domain .syntheticOpaque
      holes := holes.push (i, h)
      pure h
    else if kind == "infer" && roles[i]! == "infer" then
      mkFreshExprMVar domain
    else if kind == "instance" && roles[i]! == "instance" then do
      let x ← mkFreshExprMVar domain
      instances := instances.push (x, domain)
      pure x
    else
      throwError "Missing explicit proof or invalid binder assignment"
    term := mkApp term arg
    ty := body.instantiate1 arg
  if let some expected := goal then
    unless ← isDefEq ty expected do throwError "Instantiated conclusion does not match the goal"
  for (x, domain) in instances do
    let inst ← synthInstance (← instantiateMVars domain)
    unless ← isDefEq x inst do throwError "Incompatible instance"
  for (placeholder, evidence, domain) in deferredProofs do
    unless ← isDefEq (← inferType evidence) (← instantiateMVars domain) do
      throwError "Selected proof has wrong dependent type after result constraints and instance synthesis"
    if ← placeholder.mvarId!.isAssigned then
      throwError "Selected proof placeholder assigned before validation"
    placeholder.mvarId!.assign evidence
  let p ← instantiateMVars term
  return (p, holes)

/-- Two constraint orders for the same explicit telescope assignment. Some
    implicit parameters are determined by premise types (including instance
    types); others are determined by the expected result. A failed order
    contributes no metavariable assignments to the other. Neither order
    searches for additional proof evidence. -/
def buildDeclarationApplication (n forbidden : Name) (rows : Array Json) (goal : Option Expr)
    (allowHoles : Bool := false) (requireProof : Bool := true) : MetaM (Expr × Array (Nat × Expr)) := do
  if requireProof && goal.isSome then
    let saved ← Meta.saveState
    let attempt ← observing? (buildDeclarationApplicationCore n forbidden rows goal allowHoles requireProof false)
    if let some result := attempt then return result
    saved.restore
    buildDeclarationApplicationCore n forbidden rows goal allowHoles requireProof true
  else
    buildDeclarationApplicationCore n forbidden rows goal allowHoles requireProof false

def finishDeclarationApplication (p : Expr) (forbidden : Name) (goal : Option Expr)
    (requireProof : Bool := true) : MetaM Expr := do
  if p.hasMVar || p.hasLevelMVar || mentions p forbidden || mentions p `sorryAx then
    throwError "Unresolved or invalid declaration application"
  Lean.Meta.check p
  let ty ← inferType p
  if requireProof then
    unless ← isProp ty do throwError "Expected a proof conclusion"
  else if ← isProp ty then throwError "Expected an object result"
  if let some expected := goal then
    unless ← isDefEq ty expected do throwError "Wrong application type"
  return p

def applyDeclarationPlan (n forbidden : Name) (rows : Array Json) (goal : Expr) : MetaM Expr := do
  let (p, _) ← buildDeclarationApplication n forbidden rows (some goal)
  finishDeclarationApplication p forbidden (some goal)

elab "#duet_apply_plan " n:ident path:str rule:str payload:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let plan ← fromDecoded (Json.parse payload.getString)
    let rows ← fromDecoded (← jsonField plan "arguments").getArr?
    let j ← withNodeAt v.value (parts.drop 1) fun e => do
      let goal ← inferType e
      unless ← isProp goal do throwError "Expected a local proof goal"
      let (goalIR, _) ← (checkedEncode goal).run 12000
      unless goalIR == (← jsonField plan "goal") do throwError "Stale goal"
      let p ← applyDeclarationPlan rule.getString.toName n.getId rows goal
      let (judgment, _) ← (encodeJudgment p goal none).run 12000
      return judgment
    let output := Json.mkObj [
      ("schema", toJson (1 : Nat)), ("format", toJson "leanduet.kernel-judgment"),
      ("declaration", encodeName n.getId), ("path", toJson path.getString),
      ("universes", Json.arr (v.levelParams.toArray.map encodeName)), ("judgment", j)]
    logInfo m!"LEANDUET_JSON:{output.compress}"

/-- Check independent interpretations in one selected local context. A failed
    attempt never contributes metavariable assignments to the next one. -/
def discoursePremiseRows (p : Expr) : MetaM (Array Json) := do
  let mut choices := #[]
  for d in (← getLCtx) do
    if !d.isImplementationDetail && d.value?.isNone then
      let saved ← Meta.saveState
      let equal ← observing? (isDefEq d.type p)
      saved.restore
      if equal == some true then
        let (ty, _) ← (checkedEncode d.type).run 12000
        choices := choices.push (Json.mkObj [
          ("kind", toJson "local"), ("slot", toJson d.index),
          ("name", encodeName d.userName), ("type", ty)])
  return choices

/-- An open obligation is a contextual expected type, never an encoded
    proof. Its identity and identity substitution are local to this result.
    A dependent type with unsolved metavariables stays explicitly unresolved. -/
def contextualObligation (id origin : String) (index : Nat) (ty : Expr)
    (requiredIds : Array String := #[]) (proofIndex : Option Nat := none)
    (holeIds : Array (MVarId × String) := #[]) : MetaM Json := do
  let ty ← instantiateMVars ty
  let ((context, slots), _) ← encodeLocalContext.run 12000
  let known := !ty.hasMVar && !ty.hasLevelMVar
  let (encoded, choices) ← if known then do
      Lean.Meta.check ty
      let (j, _) ← (checkedEncode ty).run 12000
      let _ ← (roundTripExpr slots ty j).run 12000
      let choices ← if ← isProp ty then discoursePremiseRows ty else pure #[]
      pure (j, choices)
    else pure (Json.null, #[])
  let (partialType, _) ← (encodeExpr ty 96 0 (some holeIds)).run 12000
  let substitution := slots.map fun (slot, _) =>
    Json.mkObj [("from", toJson slot), ("term", Json.arr #[toJson "local", toJson slot])]
  return Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.contextual-obligation"),
    ("id", toJson id), ("origin", toJson origin), ("index", toJson index),
    ("proofIndex", toJson proofIndex), ("status", toJson "open"),
    ("context", Json.arr context), ("type", encoded), ("partialType", partialType),
    ("typeStatus", toJson (if known then "determined" else "unresolved")),
    ("display", toJson (← ppExpr ty).pretty), ("choices", Json.arr choices),
    ("requires", toJson requiredIds), ("substitution", Json.arr substitution)]

def applicationHoleIds (holes : Array (Nat × Expr)) (idPrefix : String) : Array (MVarId × String) :=
  holes.map fun (i, h) => (h.mvarId!, idPrefix ++ "/binder:" ++ toString i)

/-- The partial native application retains its exact argument positions.
    The open encoder shares the checked syntax codec but explicitly tags
    unsolved metavariables. Such expressions cannot enter decodeChecked. -/
def openApplication (rule : Name) (p : Expr) (holes : Array (Nat × Expr))
    (idPrefix : String) : MetaM Json := do
  let ((context, _), _) ← encodeLocalContext.run 12000
  let ids := applicationHoleIds holes idPrefix
  let (term, _) ← (encodeExpr (← instantiateMVars p) 96 0 (some ids)).run 12000
  let ty ← instantiateMVars (← inferType p)
  let (expected, _) ← (encodeExpr ty 96 0 (some ids)).run 12000
  return Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.open-application"),
    ("status", toJson "open"), ("rule", encodeName rule), ("context", Json.arr context),
    ("term", term), ("type", expected), ("holes", toJson (ids.map Prod.snd))]

/-- Inspect the actual creation context of each missing proof argument.
    Detect dependencies on other missing arguments from the native Expr.
    Never persist MVarId names or export a metavariable as checked evidence. -/
def applicationObligations (rule : Name) (holes : Array (Nat × Expr))
    (idPrefix : String) (requireProof : Bool := true) : MetaM (Array Json) := do
  let roles ← declarationApplicationRoles rule requireProof
  let mut result : Array Json := #[]
  for (index, h) in holes do
    let ty ← instantiateMVars (← inferType h)
    let mvars := (ty.collectMVars {}).result
    let dependencies := (holes.filter fun (_, other) => mvars.contains other.mvarId!).map
      fun (i, _) => idPrefix ++ "/binder:" ++ toString i
    let mut proofIndex := 0
    for i in [:index] do
      if roles[i]! == "proof" then proofIndex := proofIndex + 1
    let row ← h.mvarId!.withContext do
      contextualObligation (idPrefix ++ "/binder:" ++ toString index) "application-premise"
        index ty dependencies (some proofIndex) (applicationHoleIds holes idPrefix)
    result := result.push row
  return result

elab "#duet_apply_plans " n:ident path:str payload:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let plans ← fromDecoded ((← fromDecoded (Json.parse payload.getString)).getArr?)
    unless plans.size > 0 && plans.size ≤ 8 do throwError "Expected one to eight plans"
    let results ← withNodeAt v.value (parts.drop 1) fun e => do
      let goal ← inferType e
      unless ← isProp goal do throwError "Expected a local proof goal"
      let (goalIR, _) ← (checkedEncode goal).run 12000
      let mut results : Array Json := #[]
      for i in [:plans.size] do
        let plan := plans[i]!
        let rule ← fromDecoded (← jsonField plan "rule").getStr?
        let rows ← fromDecoded (← jsonField plan "arguments").getArr?
        let mode ← match plan.getObjVal? "mode" with
          | .ok m => fromDecoded m.getStr?
          | .error _ => pure "check"
        let allowHoles ← match plan.getObjVal? "allowHoles" with
          | .ok h => fromDecoded h.getBool?
          | .error _ => pure false
        let saved ← Meta.saveState
        let attempt ← observing? do
          unless goalIR == (← jsonField plan "goal") do throwError "Stale goal"
          unless mode == "check" || mode == "infer" do throwError "Unknown application mode"
          let expected := if mode == "infer" then none else some goal
          let (p, holes) ← buildDeclarationApplication rule.toName n.getId rows expected allowHoles
          if p.hasMVar || p.hasLevelMVar || !holes.isEmpty then
            if !allowHoles && mode == "check" then throwError "Unresolved declaration application"
            let obligations ← applicationObligations rule.toName holes ("application:" ++ toString i)
            let openTerm ← openApplication rule.toName p holes ("application:" ++ toString i)
            return ("blocked", Json.null, Json.arr obligations, openTerm)
          let p ← finishDeclarationApplication p n.getId expected
          let ty ← if mode == "infer" then inferType p else pure goal
          let (j, _) ← (encodeJudgment p ty none).run 12000
          let ir := Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.kernel-judgment"),
            ("declaration", encodeName n.getId), ("path", toJson path.getString),
            ("universes", Json.arr (v.levelParams.toArray.map encodeName)), ("judgment", j)]
          return ("locally-checked", ir, Json.arr #[], Json.null)
        saved.restore
        let (status, ir, obligations, openTerm) := attempt.getD ("not-validated", Json.null, Json.arr #[], Json.null)
        results := results.push (Json.mkObj [("index", toJson i), ("rule", toJson rule),
          ("status", toJson status), ("ir", ir), ("obligations", obligations), ("openApplication", openTerm)])
      return results
    let output := Json.mkObj [("schema", toJson (1 : Nat)),
      ("format", toJson "leanduet.declaration-application-results"), ("results", Json.arr results)]
    logInfo m!"LEANDUET_JSON:{output.compress}"



/-- Only bounded permutations of the explicitly supplied premise occurrences.
    The index list records which source clause feeds each proof binder. -/
def discourseOrders (n : Nat) : Array (Array Nat) :=
  if n == 1 then #[#[0]]
  else if n == 2 then #[#[0,1], #[1,0]]
  else if n == 3 then #[#[0,1,2], #[0,2,1], #[1,0,2], #[1,2,0], #[2,0,1], #[2,1,0]]
  else #[]

/-- The native declaration index retrieves possible conclusions. The same
    declaration application engine then checks each direct application.
    No tactic search, solveByElim, or theorem-specific inference table. -/
def discoverDiscourseDomains (goal : Expr) (forbidden : Name)
    (domains : Array (Array Json)) (rule : Option Name := none)
    (objectNames : Array String := #[]) : MetaM Json := do
  let premiseCount := domains.size
  let mut combinations : Array (Array Json) := #[#[]]
  let mut truncated := false
  for domain in domains do
    let mut next := #[]
    for partialRows in combinations do
      for choice in domain do
        if next.size < 16 then
          next := next.push (partialRows.push choice)
        else
          truncated := true
    combinations := next
  let mut results : Array Json := #[]
  let mut scanned := 0
  let mut attempts := 0
  if !combinations.isEmpty then
    let candidates ← match rule with
      | some name => pure #[(name, LibrarySearch.DeclMod.none)]
      | none => LibrarySearch.libSearchFindDecls goal
    let mut seen : Array Name := #[]
    for (n, direction) in candidates do
      if scanned >= 256 || attempts >= 96 || results.size >= 6 then
        truncated := true
        break
      scanned := scanned + 1
      match direction with
      | .none => pure ()
      | _ => continue
      if seen.contains n || forbidden.isPrefixOf n || n == `sorryAx then continue
      seen := seen.push n
      let saved ← Meta.saveState
      let roles? ← observing? (declarationApplicationRoles n)
      saved.restore
      let some roles := roles? | continue
      if roles.size > 128 || (roles.filter (· == "proof")).size != premiseCount then continue
      let mut objects : Array (Nat × Json) := #[]
      if !objectNames.isEmpty then
        let info ← getConstInfo n
        let explicitFlags ← forallTelescope info.type fun xs _ => xs.mapM fun x => do
          pure ((← x.fvarId!.getDecl).binderInfo == .default)
        let mut indices : Array Nat := #[]
        for i in [:roles.size] do
          if roles[i]! == "infer" && explicitFlags[i]! then indices := indices.push i
        if indices.size != objectNames.size then continue
        for i in [:indices.size] do
          let [id] ← resolveRequired objectNames[i]! | throwError "Expected exactly one explicit object"
          let d ← id.getDecl
          let (ty, _) ← (checkedEncode d.type).run 12000
          objects := objects.push (indices[i]!, Json.mkObj [("kind", toJson "local"),
            ("slot", toJson d.index), ("name", encodeName d.userName), ("type", ty)])
      for order in discourseOrders premiseCount do
        for selected in combinations do
          if attempts >= 96 || results.size >= 6 then
            truncated := true
            break
          attempts := attempts + 1
          let mut rows := #[]
          let mut proofIndex := 0
          for i in [:roles.size] do
            let role := roles[i]!
            if let some (_, row) := objects.find? (fun pair => pair.1 == i) then
              rows := rows.push row
            else if role == "proof" then
              rows := rows.push selected[order[proofIndex]!]!
              proofIndex := proofIndex + 1
            else
              rows := rows.push (Json.mkObj [("kind", toJson role)])
          let saved ← Meta.saveState
          let attempt ← observing? do
            let p ← applyDeclarationPlan n forbidden rows goal
            let (j, _) ← (encodeJudgment p goal none).run 12000
            return Json.mkObj [
              ("rule", toJson n.toString), ("judgment", j),
              ("premiseOrder", toJson order), ("arguments", Json.arr rows)]
          saved.restore
          if let some row := attempt then
            unless results.contains row do results := results.push row
  return Json.mkObj [
    ("schema", toJson (1 : Nat)), ("format", toJson "leanduet.discourse-applications"),
    ("premiseDomains", toJson domains), ("candidates", Json.arr results),
    ("scanned", toJson scanned), ("attempts", toJson attempts),
    ("truncated", toJson truncated)]

def discoverDiscourseApplications (goal : Expr) (forbidden : Name)
    (premises : Array Expr) : MetaM Json := do
  discoverDiscourseDomains goal forbidden (← premises.mapM discoursePremiseRows)

elab "#duet_discourse " n:ident path:str payload:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let data ← fromDecoded (Json.parse payload.getString)
    let texts ← fromDecoded (← jsonField data "premises").getArr?
    unless texts.size > 0 && texts.size ≤ 3 do throwError "Expected one to three premises"
    let conclusion ← fromDecoded (← jsonField data "conclusion").getStr?
    let result ← withNodeAt v.value (parts.drop 1) fun e => do
      let goal ← inferType e
      let stated ← elaborateProposition conclusion
      unless ← isDefEq stated goal do throwError "Discourse conclusion does not match the selected goal"
      let mut premises := #[]
      for text in texts do
        premises := premises.push (← elaborateProposition (← fromDecoded text.getStr?))
      discoverDiscourseApplications goal n.getId premises
    logInfo m!"LEANDUET_JSON:{result.compress}"


/-- A discourse reference imports checked evidence, not a new assumption.
    Branches are retained as separate proof arguments in the same scope. -/
def checkDiscoursePassage (steps : Array Json) (expected : Expr) (forbidden : Name) : TermElabM Json := do
  unless steps.size > 0 && steps.size ≤ 3 do throwError "Expected one to three discourse steps"
  let mut previous : Array Json := #[]
  let mut output : Array Json := #[]
  let mut obligations : Array Json := #[]
  for i in [:steps.size] do
    let step := steps[i]!
    let text ← fromDecoded (← jsonField step "conclusion").getStr?
    let goal ← elaborateProposition text
    if i + 1 == steps.size then
      unless ← isDefEq goal expected do throwError "Final discourse conclusion does not match the selected goal"
    let inputs ← fromDecoded (← jsonField step "premises").getArr?
    unless inputs.size > 0 && inputs.size ≤ 3 do throwError "Invalid premise count"
    let mut domains : Array (Array Json) := #[]
    for k in [:inputs.size] do
      let input := inputs[k]!
      let kind ← fromDecoded (← jsonField input "kind").getStr?
      if kind == "previous-conclusion" then
        unless i > 0 do throwError "Missing preceding conclusion"
        let mut evidence : Array Json := #[]
        for candidate in previous do
          let j ← jsonField candidate "judgment"
          evidence := evidence.push (Json.mkObj [
            ("kind", toJson "proof"), ("term", ← jsonField j "term"),
            ("context", ← jsonField j "context"), ("discourseStep", toJson (i-1))])
        domains := domains.push evidence
      else if kind == "formula" then
        let p ← elaborateProposition (← fromDecoded (← jsonField input "text").getStr?)
        let domain ← discoursePremiseRows p
        domains := domains.push domain
        if domain.isEmpty then
          let id := "step:" ++ toString i ++ "/premise:" ++ toString k
          obligations := obligations.push (← contextualObligation id "discourse-premise" k p)
      else throwError "Unknown discourse premise kind"
    let rule ← match step.getObjVal? "rule" with
      | .ok j => some <$> ((fun (v : String) => v.toName) <$> fromDecoded j.getStr?)
      | .error _ => pure none
    let objectNames ← match step.getObjVal? "objects" with
      | .ok j => (← fromDecoded j.getArr?).mapM (fun v => fromDecoded v.getStr?)
      | .error _ => pure #[]
    let row ← discoverDiscourseDomains goal forbidden domains rule objectNames
    output := output.push row
    previous ← fromDecoded (← jsonField row "candidates").getArr?
    if previous.isEmpty then
      let deps ← obligations.mapM (fun o => do fromDecoded (← jsonField o "id").getStr?)
      obligations := obligations.push (← contextualObligation ("step:" ++ toString i ++ "/conclusion") "discourse-conclusion" i goal deps)
      break
  return Json.mkObj [("schema", toJson (1 : Nat)),
    ("format", toJson "leanduet.discourse-passage-results"),
    ("steps", Json.arr output), ("obligations", Json.arr obligations),
    ("remainingSteps", toJson (steps.size - output.size)), ("complete", toJson (output.size == steps.size && !previous.isEmpty))]


elab "#duet_discourse_passage " n:ident path:str payload:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let steps ← fromDecoded ((← fromDecoded (Json.parse payload.getString)).getArr?)
    unless steps.size > 0 && steps.size ≤ 3 do throwError "Expected one to three discourse steps"
    let result ← withNodeAt v.value (parts.drop 1) fun e => do
      let expected ← inferType e
      checkDiscoursePassage steps expected n.getId
    logInfo m!"LEANDUET_JSON:{result.compress}"



/-- Open a witness only inside the continuation of Exists.elim.
    No name or proof is introduced in the surrounding context. -/
def checkWitnessDiscourse (data : Json) (expected : Expr) (forbidden : Name) : TermElabM Json := do
  let sourceName ← fromDecoded (← jsonField data "source").getStr?
  let witnessName ← fromDecoded (← jsonField data "witness").getStr?
  let propertyName ← fromDecoded (← jsonField data "propertyName").getStr?
  let propertyText ← fromDecoded (← jsonField data "property").getStr?
  let steps ← fromDecoded (← jsonField data "steps").getArr?
  unless ← isProp expected do throwError "Expected an outer proof goal"
  unless witnessName != propertyName do throwError "Duplicate introduced names"
  for d in (← getLCtx) do
    if d.userName.toString == witnessName || d.userName.toString == propertyName then
      throwError "Introduced name shadows a live declaration"
  let [sourceId] ← resolveRequired sourceName | throwError "Expected one existing existence proof"
  let evidence := mkFVar sourceId
  let existsType ← whnf (← inferType evidence)
  let args := existsType.getAppArgs
  unless existsType.getAppFn.isConstOf `Exists && args.size == 2 do
    throwError "Expected a checked existential premise"
  let carrier := args[0]!
  let predicate := args[1]!
  let (inner, closed) ← withLocalDeclD witnessName.toName carrier fun x => do
    let property := mkApp predicate x
    withLocalDeclD propertyName.toName property fun hx => do
      let stated ← elaborateProposition propertyText
      unless ← isDefEq stated property do throwError "Stated witness property does not match the existential predicate"
      let checked ← checkDiscoursePassage steps expected forbidden
      let complete ← fromDecoded (← jsonField checked "complete").getBool?
      -- Close the branch over its two introduced local variables.
      let mut terms : Array Expr := #[]
      if complete then
        let allSteps ← fromDecoded (← jsonField checked "steps").getArr?
        let candidates ← fromDecoded (← jsonField allSteps.back! "candidates").getArr?
        let mut slots : Array (Nat × Expr) := #[]
        for d in (← getLCtx) do
          slots := slots.push (d.index, mkFVar d.fvarId)
        for candidate in candidates do
          let p ← decodeChecked slots (← jsonField (← jsonField candidate "judgment") "term")
          let continuation ← mkLambdaFVars #[x, hx] p
          terms := terms.push (← mkAppM `Exists.elim #[evidence, continuation])
      return (checked, terms)
  let mut candidates : Array Json := #[]
  for proof in closed do
    let p ← finishDeclarationApplication proof forbidden (some expected)
    let (j, _) ← (encodeJudgment p expected none).run 12000
    candidates := candidates.push j
  return Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.witness-discourse"),
    ("branch", inner), ("candidates", Json.arr candidates),
    ("complete", toJson (!candidates.isEmpty))]

elab "#duet_witness_discourse " n:ident path:str payload:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let data ← fromDecoded (Json.parse payload.getString)
    let result ← withNodeAt v.value (parts.drop 1) fun e => do
      checkWitnessDiscourse data (← inferType e) n.getId
    logInfo m!"LEANDUET_JSON:{result.compress}"


/-- Introduce only binders actually present in the expected proposition.
    Each explicit mathematical type must agree with the native domain. -/
partial def checkIntroductions (introductions : List Json) (steps : Array Json)
    (goal : Expr) (forbidden : Name) : TermElabM (Json × Array Expr) := do
  match introductions with
  | [] =>
    let checked ← checkDiscoursePassage steps goal forbidden
    let complete ← fromDecoded (← jsonField checked "complete").getBool?
    let mut terms : Array Expr := #[]
    if complete then
      let allSteps ← fromDecoded (← jsonField checked "steps").getArr?
      let candidates ← fromDecoded (← jsonField allSteps.back! "candidates").getArr?
      let mut slots : Array (Nat × Expr) := #[]
      for d in (← getLCtx) do
        slots := slots.push (d.index, mkFVar d.fvarId)
      for candidate in candidates do
        let j ← jsonField candidate "judgment"
        terms := terms.push (← decodeChecked slots (← jsonField j "term"))
    return (checked, terms)
  | introduction :: rest =>
    let name ← fromDecoded (← jsonField introduction "name").getStr?
    let kind ← fromDecoded (← jsonField introduction "kind").getStr?
    let typeText ← fromDecoded (← jsonField introduction "type").getStr?
    for d in (← getLCtx) do
      if d.userName.toString == name then throwError "Introduced name shadows a live declaration"
    let .forallE _ domain body bi ← whnf goal | throwError "Expected a dependent function or implication goal"
    let proofBinder ← isProp domain
    unless (kind == "assume" && proofBinder) || (kind == "arbitrary" && !proofBinder) do
      throwError "Introduction kind does not match the goal binder"
    let stx ← match Parser.runParserCategory (← getEnv) `term typeText with
      | .ok stx => pure stx
      | .error err => throwError "{err}"
    let stated ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    let stated ← instantiateMVars stated
    unless !stated.hasMVar && !stated.hasLevelMVar && (← isDefEq stated domain) do
      throwError "Stated introduction type does not match the goal domain"
    withLocalDecl name.toName bi domain fun x => do
      let (checked, terms) ← checkIntroductions rest steps (body.instantiate1 x) forbidden
      let closed ← terms.mapM fun p => mkLambdaFVars #[x] p
      return (checked, closed)

elab "#duet_intro_discourse " n:ident path:str payload:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let data ← fromDecoded (Json.parse payload.getString)
    let introductions ← fromDecoded (← jsonField data "introductions").getArr?
    let steps ← fromDecoded (← jsonField data "steps").getArr?
    unless introductions.size > 0 && introductions.size ≤ 3 do throwError "Expected one to three introductions"
    let result ← withNodeAt v.value (parts.drop 1) fun e => do
      let expected ← inferType e
      unless ← isProp expected do throwError "Expected an outer proof goal"
      let (inner, closed) ← checkIntroductions introductions.toList steps expected n.getId
      let mut candidates : Array Json := #[]
      for proof in closed do
        let p ← finishDeclarationApplication proof n.getId (some expected)
        let (j, _) ← (encodeJudgment p expected none).run 12000
        candidates := candidates.push j
      return Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.intro-discourse"),
        ("branch", inner), ("candidates", Json.arr candidates),
        ("complete", toJson (!candidates.isEmpty))]
    logInfo m!"LEANDUET_JSON:{result.compress}"

/-- The expected type and the supplied ordinary arguments instantiate the
    native telescope. Omitted proof binders become explicit obligations.
    This is an object-construction request, not a proof search request. -/
def objectConstructionRows (rule : Name) (objects proofs : Array String)
    (requireProof : Bool := false) : MetaM (Array Json) := do
  let roles ← declarationApplicationRoles rule requireProof
  let ci ← getConstInfo rule
  let explicitFlags ← forallTelescope ci.type fun xs _ => xs.mapM fun x => do
    pure ((← x.fvarId!.getDecl).binderInfo == .default)
  do
    let mut rows : Array Json := #[]
    let mut objIndex := 0
    let mut proofIndex := 0
    for i in [:roles.size] do
      let role := roles[i]!
      let mut selected : Option String := none
      if role == "proof" then
        selected := proofs[proofIndex]?
        proofIndex := proofIndex + 1
      else if role == "infer" && explicitFlags[i]! then
        selected := objects[objIndex]?
        unless selected.isSome do throwError "Missing explicit object argument at binder {i}"
        objIndex := objIndex + 1
      let row ← if let some name := selected then do
        if name == "?" && role == "proof" then
          pure (Json.mkObj [("kind", toJson "hole")])
        else
          let ids ← resolveRequired name
          let [id] := ids | throwError "Expected exactly one local argument"
          let localDecl ← id.getDecl
          let (ty, _) ← (checkedEncode localDecl.type).run 12000
          pure (Json.mkObj [("kind", toJson "local"), ("slot", toJson localDecl.index),
            ("name", encodeName localDecl.userName), ("type", ty)])
      else if role == "proof" then
        pure (Json.mkObj [("kind", toJson "hole")])
      else pure (Json.mkObj [("kind", toJson role)])
      rows := rows.push row
    unless objIndex == objects.size && proofs.size ≤ proofIndex do
      throwError "Too many supplied object or proof arguments"
    return rows

elab "#duet_object_obligations " n:ident path:str payload:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let data ← fromDecoded (Json.parse payload.getString)
    let rule ← fromDecoded (← jsonField data "rule").getStr?
    let expectedText ← fromDecoded (← jsonField data "expected").getStr?
    let objects ← (← fromDecoded (← jsonField data "objects").getArr?).mapM (fun j => fromDecoded j.getStr?)
    let proofs ← (← fromDecoded (← jsonField data "proofs").getArr?).mapM (fun j => fromDecoded j.getStr?)
    let result ← withNodeAt v.value (parts.drop 1) fun _ => do
      let stx ← match Parser.runParserCategory (← getEnv) `term expectedText with
        | .ok stx => pure stx
        | .error err => throwError "{err}"
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar || expected.hasLevelMVar || (← isProp expected) then
        throwError "Expected a determined non-proposition object type"
      let rows ← objectConstructionRows rule.toName objects proofs
      let (p, holes) ← buildDeclarationApplication rule.toName n.getId rows (some expected) true false
      let obligations ← applicationObligations rule.toName holes "object" false
      let openTerm ← if holes.isEmpty && !p.hasMVar && !p.hasLevelMVar then pure Json.null
        else openApplication rule.toName p holes "object"
      let judgment ← if holes.isEmpty && !p.hasMVar && !p.hasLevelMVar then do
          let p ← finishDeclarationApplication p n.getId (some expected) false
          let (j, _) ← (encodeJudgment p expected none).run 12000
          pure j
        else pure Json.null
      return Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.object-obligations"),
        ("rule", toJson rule), ("status", toJson (if judgment == Json.null then "blocked" else "locally-checked")),
        ("expected", toJson (← ppExpr expected).pretty), ("judgment", judgment),
        ("obligations", Json.arr obligations), ("openApplication", openTerm)]
    logInfo m!"LEANDUET_JSON:{result.compress}"

/-- Compact projection for larger imported proofs. Slots are resolved in the
    enclosing binder stack. The full expression is stored once at the root. -/
private def occurrenceEvidence (e ty : Expr) : MetaM Json := do
  let mut uses := #[]
  let mut typeUses := #[]
  for d in (← getLCtx) do
    if e.containsFVar d.fvarId then uses := uses.push d.index
    if ty.containsFVar d.fvarId then typeUses := typeUses.push d.index
  let mut binder := Json.null
  match e with
  | .lam n t .. | .letE n t .. =>
    binder := Json.mkObj [("name", toJson n.toString), ("isProof", toJson (← isProp t)),
      ("type", (← (checkedEncode t).run 24000).1),
      ("display", toJson (← ppExpr t).pretty)]
  | _ => pure ()
  let head := e.getAppFn.consumeMData
  let global := head.constName?.map Name.toString
  let slot ← if let .fvar id := head then pure (some (← id.getDecl).index) else pure none
  return Json.mkObj [("claim", (← (checkedEncode ty).run 24000).1),
    ("display", toJson (← ppExpr ty).pretty), ("binder", binder),
    ("termSlots", toJson uses), ("typeSlots", toJson typeUses),
    ("proofLet", toJson (← propositionLetParts? e).isSome),
    ("globalHead", toJson global), ("localHead", toJson slot)]

/-- Per-occurrence evidence, including inserted implicits. Dependencies refer
    to the abstract telescope, roles to the actual instantiated domains.
    A type parameter may specialize to Prop, making a later argument a proof. -/
def applicationEvidence (e ty : Expr) : MetaM Json := do
  let head := e.getAppFn
  let args := e.getAppArgs
  if args.size > 128 then return Json.null
  let info ← getFunInfoNArgs head args.size
  -- A result can become a function only after specialization. Don't claim
  -- complete dependencies when the abstract telescope ends early.
  unless info.paramInfo.size == args.size do return Json.null
  let mut signature ← inferType head
  let mut rows := #[]
  for i in [:args.size] do
    let .forallE n domain body bi ← whnf signature | return Json.null
    let a := args[i]!
    let p := info.paramInfo[i]!
    unless bi == p.binderInfo && (← isDefEq (← inferType a) domain) do return Json.null
    let proof ← isProp domain
    let operand ← if bi == .default && !proof then do pure (toJson (← ppExpr a).pretty) else pure Json.null
    let isSort := (← whnf domain).isSort
    let role := if bi == .instImplicit then "instance" else if proof then "proof"
      else if isSort then "type-or-proposition" else "object"
    rows := rows.push (Json.mkObj [
      ("index", toJson i), ("binder", encodeName n), ("visibility", toJson (binderTag bi)),
      ("operand", operand),
      ("role", toJson role), ("isProof", toJson proof), ("backDeps", toJson p.backDeps),
      ("domain", (← (checkedEncode domain).run 2048).1)])
    signature := body.instantiate1 a
  unless ← isDefEq signature ty do return Json.null
  return Json.mkObj [("status", toJson "lean-fun-info"), ("roles", Json.arr rows),
    ("resultDeps", toJson info.resultDeps)]

/-- A recursive proof projection of the native judgment, not a second type
    checker. Every child is checked in its actual local context. Retain the
    complete native expression as the complement of the proof projection.
    Paths here address raw kernel applications, not the pretty reading tree. -/
partial def recursiveProofNode (e : Expr) (path : String) (fuel budget : Nat) (compact : Bool := false) :
    MetaM (Json × Nat) := do
  if fuel == 0 || budget == 0 then
    throwError "Recursive proof IR exceeds its inspection budget"
  if let .mdata _ body := e then
    return ← recursiveProofNode body path (fuel - 1) budget compact
  let ty ← inferType e
  unless ← isProp ty do throwError "Expected a proof at this node"
  let judgment ← if compact then occurrenceEvidence e ty else
    Prod.fst <$> (encodeJudgment e ty none).run 12000
  let mut remaining := budget - 1
  let mut edges : Array Json := #[]
  let mut kind := "opaque"
  let mut binderSlot := Json.null
  match e with
  | .app .. =>
    kind := "application"
    let head := e.getAppFn
    if ← isProp (← inferType head) then
      let (child, rest) ← recursiveProofNode head (path ++ "/head") (fuel - 1) remaining compact
      remaining := rest
      edges := edges.push (Json.mkObj [("role", toJson "head"), ("node", child)])
    let args := e.getAppArgs
    for i in [:args.size] do
      let a := args[i]!
      if ← isProp (← inferType a) then
        let (child, rest) ← recursiveProofNode a (path ++ "/arg" ++ toString i) (fuel - 1) remaining compact
        remaining := rest
        edges := edges.push (Json.mkObj [("role", toJson "argument"), ("index", toJson i), ("node", child)])
  | .lam n t b bi =>
    kind := "lambda"
    let (child, rest, slot) ← withLocalDecl n bi t fun x => do
      let (child, rest) ← recursiveProofNode (b.instantiate1 x) (path ++ "/body") (fuel - 1) remaining compact
      let decl ← x.fvarId!.getDecl
      return (child, rest, decl.index)
    remaining := rest
    binderSlot := toJson slot
    edges := edges.push (Json.mkObj [("role", toJson "body"), ("node", child)])
  | .letE n t v b _ =>
    kind := "let"
    if ← isProp t then
      let (child, rest) ← recursiveProofNode v (path ++ "/value") (fuel - 1) remaining compact
      remaining := rest
      edges := edges.push (Json.mkObj [("role", toJson "value"), ("node", child)])
    let (child, rest, slot) ← withLetDecl n t v fun x => do
      let (child, rest) ← recursiveProofNode (b.instantiate1 x) (path ++ "/body") (fuel - 1) remaining compact
      let decl ← x.fvarId!.getDecl
      return (child, rest, decl.index)
    remaining := rest
    binderSlot := toJson slot
    edges := edges.push (Json.mkObj [("role", toJson "body"), ("node", child)])
  | .fvar _ => kind := "hypothesis"
  | .const .. => kind := "reference"
  | _ => pure ()
  let extra ← if !compact && e.isApp then do
    let info ← withoutModifyingState <| observing? (applicationEvidence e ty)
    pure [("applicationInfo", info.getD Json.null)]
  else pure []
  return (Json.mkObj (extra ++ [("path", toJson path), ("kind", toJson kind),
    ("judgment", judgment), ("binderSlot", binderSlot), ("edges", Json.arr edges)]), remaining)

/-- One occurrence projection for checked draft terms and existing Lean proofs.
    Failure to inspect a large term does not turn a checked judgment into an
    unchecked proof. The caller retains the native judgment as complement. -/
def projectRecursiveProof (e : Expr) (decl : Name) (levels : List Name)
    (path : String) : MetaM Json := do
  let (root, _) ← recursiveProofNode e "proof" 24 48
  return Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.recursive-proof-ir"),
    ("declaration", encodeName decl), ("universes", Json.arr (levels.toArray.map encodeName)),
    ("selectedPath", toJson path), ("root", root)]

def draftProofProjection (j : Json) (decl : Name) : MetaM Json := do
  let mut slots : Array (Nat × Expr) := #[]
  for d in (← getLCtx) do
    slots := slots.push (d.index, mkFVar d.fvarId)
  let saved ← Meta.saveState
  let result ← observing? do
    let p ← decodeChecked slots (← jsonField j "term")
    let ir ← projectRecursiveProof p decl [] "draft"
    let root ← jsonField ir "root"
    let recovered ← jsonField root "judgment"
    for field in ["context", "term"] do
      unless (← jsonField recovered field) == (← jsonField j field) do
        throwError "Draft occurrence projection changed its checked evidence"
    let expected ← decodeChecked slots (← jsonField j "type")
    unless ← isDefEq (← inferType p) expected do
      throwError "Draft occurrence projection changed its conclusion"
    return ir
  saved.restore
  match result with
  | some ir => return Json.mkObj [("status", toJson "projected"), ("ir", ir)]
  | none => return Json.mkObj [("status", toJson "unavailable"), ("ir", Json.null)]

elab "#duet_proof_ir " n:ident path:str : command => do
  liftTermElabM do
    let .thmInfo v ← getConstInfo n.getId | throwError "Expected a theorem"
    let parts := path.getString.splitOn "/"
    unless parts.head? == some "root" do throwError "Invalid root path"
    let result ← withNodeAt v.value (parts.drop 1) fun e => do
      projectRecursiveProof e n.getId v.levelParams path.getString
    logInfo m!"LEANDUET_JSON:{result.compress}"

/-- Close a real native telescope and admit a checked declaration. Neither
    theorems nor transparent nonrecursive definitions may introduce
    recovery axioms into the following document environment. -/
def admitDocumentDeclaration (name : Name) (ty value : Expr)
    (prior : Array Name) (definition : Bool) : MetaM Json := do
  if ty.hasFVar || value.hasFVar || ty.hasMVar || value.hasMVar ||
      ty.hasLevelMVar || value.hasLevelMVar ||
      mentions ty `sorryAx || mentions value `sorryAx ||
      mentions ty name || mentions value name then
    throwError "Document declaration is not closed"
  let originalEnv ← getEnv
  try
    withOptions (fun o => (o.setBool `Elab.async false).setBool `debug.skipKernelTC false) do
      if definition then
        let height := getMaxHeight (← getEnv) value + 1
        Lean.addDecl (.defnDecl {
          name := name
          levelParams := []
          type := ty
          value := value
          hints := .regular height
          safety := .safe
        })
      else
        Lean.addDecl (.thmDecl { name := name, levelParams := [], type := ty, value := value })
    let info ← getConstInfo name
    match info with
    | .defnInfo _ => unless definition do throwError "Expected a kernel theorem"
    | .thmInfo _ => if definition then throwError "Expected a kernel definition"
    | _ => throwError "Invalid declaration admission"
    let axioms ← collectAxioms name
    if axioms.contains `sorryAx then throwError "Document declaration depends on sorryAx"
  catch ex =>
    setEnv originalEnv
    throw ex
  let used := ty.getUsedConstants ++ value.getUsedConstants
  let deps := prior.filter fun n => used.contains n
  return Json.mkObj [("status", toJson "kernel-admitted"),
    ("dependencies", toJson (deps.map Name.toString)),
    ("visiblePrefix", toJson (prior.map Name.toString))]

def checkDocumentDefinition (data : Json) (name : Name) (prior : Array Name) : TermElabM Json := do
  let tyText ← fromDecoded (← jsonField data "type").getStr?
  let valueText ← fromDecoded (← jsonField data "value").getStr?
  let typeSyntax ← match Parser.runParserCategory (← getEnv) `term tyText with
    | .ok stx => pure stx
    | .error err => throwError "{err}"
  let ty ← Term.elabType typeSyntax
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let valueSyntax ← match Parser.runParserCategory (← getEnv) `term valueText with
    | .ok stx => pure stx
    | .error err => throwError "{err}"
  let value ← Term.elabTerm valueSyntax (some ty)
  Term.synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  if ty.hasMVar || ty.hasLevelMVar || value.hasMVar || value.hasLevelMVar then
    throwError "Definition has unresolved type information"
  Lean.Meta.check value
  unless ← isDefEq (← inferType value) ty do throwError "Definition has the wrong type"
  let (judgment, _) ← (encodeJudgment value ty none).run 12000
  let mut xs : Array Expr := #[]
  for d in (← getLCtx) do xs := xs.push (mkFVar d.fvarId)
  let closedType ← mkForallFVars xs ty (usedLetOnly := false)
  let closedValue ← mkLambdaFVars xs value (usedLetOnly := false)
  let publication ← admitDocumentDeclaration name closedType closedValue prior true
  let .defnInfo admitted ← getConstInfo name | throwError "Expected admitted definition"
  let (typeIR, _) ← (checkedEncode admitted.type).run 12000
  let (valueIR, _) ← (checkedEncode admitted.value).run 12000
  return Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.draft-definition"),
    ("judgment", judgment), ("closedType", typeIR), ("closedValue", valueIR),
    ("publication", publication), ("complete", toJson true)]

/-- Check a new mathematical draft in a native dependent context, without
    inventing a theorem or assuming its goal. The same continuation checker
    serves existing proof occurrences and new drafts. -/
partial def checkDraftContext (bindings : List Json) (data : Json)
    (forbidden : Name) (publish : Bool := false) (prior : Array Name := #[]) : TermElabM Json := do
  match bindings with
  | binding :: rest =>
    let name ← fromDecoded (← jsonField binding "name").getStr?
    let kind ← fromDecoded (← jsonField binding "kind").getStr?
    let text ← fromDecoded (← jsonField binding "type").getStr?
    for d in (← getLCtx) do
      if d.userName.toString == name then throwError "Duplicate context name"
    let stx ← match Parser.runParserCategory (← getEnv) `term text with
      | .ok stx => pure stx
      | .error err => throwError "{err}"
    let ty ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    if ty.hasMVar || ty.hasLevelMVar || mentions ty `sorryAx then
      throwError "Context type is not determined"
    if kind == "define" then
      let valueText ← fromDecoded (← jsonField binding "value").getStr?
      let valueStx ← match Parser.runParserCategory (← getEnv) `term valueText with
        | .ok stx => pure stx
        | .error err => throwError "{err}"
      let value ← Term.elabTerm valueStx (some ty)
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars value
      if value.hasMVar || value.hasLevelMVar || mentions value `sorryAx then
        throwError "Context definition is not determined"
      Lean.Meta.check value
      unless ← isDefEq (← inferType value) ty do throwError "Definition has the wrong type"
      withLetDecl name.toName ty value fun _ =>
        checkDraftContext rest data forbidden publish prior
    else
      if kind == "assume" then
        unless ← isProp ty do throwError "An assumption must be a proposition"
      else unless kind == "given" || kind == "instance" do
        throwError "Unknown context binder kind"
      let bi := if kind == "instance" then BinderInfo.instImplicit else BinderInfo.default
      withLocalDecl name.toName bi ty fun _ =>
        checkDraftContext rest data forbidden publish prior
  | [] =>
    if (data.getObjVal? "kind").toOption == some (toJson "definition") then
      unless publish do throwError "Global definitions require a document environment"
      return ← checkDocumentDefinition data forbidden prior
    let expected ← elaborateProposition (← fromDecoded (← jsonField data "goal").getStr?)
    let mode ← fromDecoded (← jsonField data "mode").getStr?
    let request ← jsonField data "request"
    let (branch, judgments) ← if mode == "application" then do
        let rule ← fromDecoded (← jsonField request "rule").getStr?
        let objects ← (← fromDecoded (← jsonField request "objects").getArr?).mapM (fun j => fromDecoded j.getStr?)
        let proofs ← (← fromDecoded (← jsonField request "proofs").getArr?).mapM (fun j => fromDecoded j.getStr?)
        let rows ← objectConstructionRows rule.toName objects proofs true
        let (p, holes) ← buildDeclarationApplication rule.toName forbidden rows (some expected) true
        let obligations ← applicationObligations rule.toName holes "draft/application"
        let mut candidates : Array Json := #[]
        if holes.isEmpty && !p.hasMVar && !p.hasLevelMVar then
          let p ← finishDeclarationApplication p forbidden (some expected)
          let (j, _) ← (encodeJudgment p expected none).run 12000
          candidates := candidates.push j
        let openTerm ← if candidates.isEmpty then openApplication rule.toName p holes "draft/application"
          else pure Json.null
        pure (Json.mkObj [("steps", Json.arr #[]), ("obligations", Json.arr obligations), ("openApplication", openTerm),
          ("rule", toJson rule), ("complete", toJson (!candidates.isEmpty))], candidates)
      else if mode == "witness" then do
        let checked ← checkWitnessDiscourse request expected forbidden
        pure (← jsonField checked "branch", ← fromDecoded (← jsonField checked "candidates").getArr?)
      else do
        let steps ← fromDecoded (← jsonField request "steps").getArr?
        let introductions ← if mode == "intro" then
            fromDecoded (← jsonField request "introductions").getArr?
          else if mode == "passage" then pure #[]
          else throwError "Unknown draft mode"
        let (checked, terms) ← checkIntroductions introductions.toList steps expected forbidden
        let mut candidates : Array Json := #[]
        for proof in terms do
          let p ← finishDeclarationApplication proof forbidden (some expected)
          let (j, _) ← (encodeJudgment p expected none).run 12000
          unless candidates.contains j do candidates := candidates.push j
        pure (checked, candidates)
    let mut unique : Array Json := #[]
    for j in judgments do
      unless unique.contains j do unique := unique.push j
    let mut obligations ← fromDecoded (← jsonField branch "obligations").getArr?
    if unique.isEmpty then
      let deps ← obligations.mapM (fun o => do fromDecoded (← jsonField o "id").getStr?)
      obligations := obligations.push (← contextualObligation "draft/goal" "draft-goal" 0 expected deps)
    -- Bound additional serialized evidence; the original judgments remain
    -- available when a recursive view would exceed the service budget.
    let mut projections : Array Json := #[]
    let mut remainingBytes : Nat := 96 * 1024
    for j in unique do
      let projection ← if remainingBytes > 0 then draftProofProjection j forbidden
        else pure (Json.mkObj [("status", toJson "unavailable"), ("ir", Json.null)])
      let bytes := projection.compress.utf8ByteSize
      if bytes > remainingBytes then
        projections := projections.push (Json.mkObj [("status", toJson "unavailable"), ("ir", Json.null)])
      else
        projections := projections.push projection
        remainingBytes := remainingBytes - bytes
    -- A document declaration is admitted only after choosing a complete,
    -- unambiguous checked term. Abstract over its actual native telescope
    -- (including lets) and let the kernel check the closed theorem.
    let mut publication := Json.null
    if publish && unique.size == 1 && obligations.isEmpty then
      let steps ← fromDecoded (← jsonField branch "steps").getArr?
      let truncated := steps.any fun row => (row.getObjVal? "truncated").toOption == some (toJson true)
      unless truncated do
        let mut slots : Array (Nat × Expr) := #[]
        for d in (← getLCtx) do
          slots := slots.push (d.index, mkFVar d.fvarId)
        let p ← decodeChecked slots (← jsonField unique[0]! "term")
        let p ← finishDeclarationApplication p forbidden (some expected)
        let xs := slots.map Prod.snd
        let ty ← mkForallFVars xs expected (usedLetOnly := false)
        let value ← mkLambdaFVars xs p (usedLetOnly := false)
        publication ← admitDocumentDeclaration forbidden ty value prior false
    return Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.draft-discourse"),
      ("branch", branch), ("candidates", Json.arr unique), ("projections", Json.arr projections),
      ("obligations", Json.arr obligations), ("publication", publication),
      ("complete", toJson (!unique.isEmpty))]

elab "#duet_draft_discourse " payload:str : command => do
  liftTermElabM do
    let data ← fromDecoded (Json.parse payload.getString)
    let name ← fromDecoded (← jsonField data "name").getStr?
    if (← getEnv).contains name.toName then throwError "Draft declaration name already exists"
    let bindings ← fromDecoded (← jsonField data "bindings").getArr?
    unless bindings.size ≤ 32 do throwError "Draft context exceeds 32 binders"
    let result ← checkDraftContext bindings.toList data name.toName
    logInfo m!"LEANDUET_JSON:{result.compress}"


/-- The same native section transition is used by cold document checking
    and individual Lean command snapshots. An incomplete prefix never
    supplies assumptions to the next section. -/
def checkDocumentSection (plan : Json) (prior : Array Name) : TermElabM Json := do
  let name ← fromDecoded (← jsonField plan "name").getStr?
  let n := name.toName
  if (← getEnv).contains n then throwError "Duplicate or existing document declaration {n}"
  for prev in prior do
    match (← getEnv).find? prev with
    | some (.thmInfo _) | some (.defnInfo _) => pure ()
    | _ =>
      return Json.mkObj [("name", toJson name), ("status", toJson "not-elaborated"), ("result", Json.null)]
  let bindings ← fromDecoded (← jsonField plan "bindings").getArr?
  unless bindings.size ≤ 32 do throwError "Draft context exceeds 32 binders"
  let result ← checkDraftContext bindings.toList plan n true prior
  let admitted := (← jsonField result "publication") != Json.null
  return Json.mkObj [("name", toJson name),
    ("status", toJson (if admitted then "kernel-admitted" else "blocked")), ("result", result)]

/-- This guard is generated before the section commands. Imported constants
    cannot masquerade as earlier document theorems. -/
elab "#duet_document_begin " payload:str : command => do
  liftTermElabM do
    let names ← fromDecoded ((← fromDecoded (Json.parse payload.getString)).getArr?)
    unless names.size >= 1 && names.size ≤ 8 do throwError "Expected one to eight document sections"
    let mut seen : Array Name := #[]
    for entry in names do
      let n := (← fromDecoded entry.getStr?).toName
      if seen.contains n || (← getEnv).contains n then
        throwError "Duplicate or existing document declaration {n}"
      seen := seen.push n

/-- Each declaration is one command so the Lean server owns its environment
    snapshot and invalidation. Diagnostics carry an explicit section index. -/
elab "#duet_document_section " payload:str : command => do
  liftTermElabM do
    let data ← fromDecoded (Json.parse payload.getString)
    let index ← fromDecoded (← jsonField data "index").getNat?
    let preceding ← fromDecoded (← jsonField data "prior").getArr?
    unless index == preceding.size && index < 8 do throwError "Invalid document section index"
    let prior ← preceding.mapM fun j => do pure (← fromDecoded j.getStr?).toName
    let row ← checkDocumentSection (← jsonField data "plan") prior
    -- Diagnostic-only observation, not a mathematical identity. A reused
    -- command snapshot retains this stamp; a fresh execution emits a new one.
    let stamp ← IO.monoNanosNow
    let result := Json.mkObj [("index", toJson index), ("section", row), ("executionStamp", toJson (toString stamp))]
    logInfo m!"LEANDUET_SECTION:{result.compress}"

/-- Ordered, request-local mathematical environment. A blocked section
    cannot be introduced as a hypothesis, axiom or sorry for later sections.
    Stop at the first non-admitted section, rather than guess independence. -/
elab "#duet_draft_document " payload:str : command => do
  liftTermElabM do
    let plans ← fromDecoded ((← fromDecoded (Json.parse payload.getString)).getArr?)
    unless plans.size >= 1 && plans.size ≤ 8 do throwError "Expected one to eight document sections"
    let mut names : Array Name := #[]
    for plan in plans do
      let name ← fromDecoded (← jsonField plan "name").getStr?
      let n := name.toName
      if names.contains n || (← getEnv).contains n then
        throwError "Duplicate or existing document declaration {n}"
      names := names.push n
    let mut prior : Array Name := #[]
    let mut sections : Array Json := #[]
    for i in [:plans.size] do
      let plan := plans[i]!
      let n := names[i]!
      let row ← checkDocumentSection plan prior
      let admitted := (← jsonField row "status") == toJson "kernel-admitted"
      sections := sections.push row
      if !admitted then break
      prior := prior.push n
    for i in [sections.size:plans.size] do
      sections := sections.push (Json.mkObj [("name", toJson names[i]!.toString),
        ("status", toJson "not-elaborated"), ("result", Json.null)])
    let result := Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.native-document"),
      ("sections", Json.arr sections), ("complete", toJson (prior.size == plans.size))]
    logInfo m!"LEANDUET_JSON:{result.compress}"

/-- Recover a bounded explicit definition from the actual kernel value.
    Pretty printing is only a proposed realization. The closed expression
    encodings are the independent round-trip acceptance criterion. -/
def readDocumentDefinition (n : Name) : MetaM Json := do
  let .defnInfo d ← getConstInfo n | throwError "Expected a transparent definition"
  unless d.levelParams.isEmpty && d.safety == .safe do
    throwError "Unsupported polymorphic or unsafe definition"
  let axioms ← collectAxioms n
  if axioms.contains `sorryAx then throwError "Definition depends on sorryAx"
  let (typeIR, _) ← (checkedEncode d.type).run 12000
  let (valueIR, _) ← (checkedEncode d.value).run 12000
  lambdaTelescope d.value fun xs body => do
    unless xs.size ≤ 32 do throwError "Definition telescope exceeds inspection limit"
    let declared ← instantiateForall d.type xs
    let judgment ← withOptions (fun o => o.setBool `pp.fullNames true) do
      let (j, _) ← (encodeJudgment body declared none).run 12000
      pure j
    let rebuiltType ← mkForallFVars xs declared (usedLetOnly := false)
    let rebuiltValue ← mkLambdaFVars xs body (usedLetOnly := false)
    let (recoveredType, _) ← (checkedEncode rebuiltType).run 12000
    let (recoveredValue, _) ← (checkedEncode rebuiltValue).run 12000
    unless recoveredType == typeIR && recoveredValue == valueIR do
      throwError "Definition telescope has no exact supported projection"
    let mut bindings : Array Json := #[]
    for x in xs do
      let localDecl ← x.fvarId!.getDecl
      if localDecl.isImplementationDetail || localDecl.binderInfo != .default then
        throwError "Definition reading currently requires explicit visible parameters"
      let display ← withOptions (fun o => o.setBool `pp.fullNames true) do
        pure (← ppExpr localDecl.type).pretty
      bindings := bindings.push (Json.mkObj [("name", toJson localDecl.userName.toString),
        ("type", toJson display), ("kind", toJson "given")])
    return Json.mkObj [("name", toJson n.toString), ("judgment", judgment),
      ("bindings", Json.arr bindings), ("closedType", typeIR), ("closedValue", valueIR)]

elab "#duet_read_definitions " payload:str : command => do
  liftTermElabM do
    let names ← fromDecoded ((← fromDecoded (Json.parse payload.getString)).getArr?)
    unless names.size >= 1 && names.size ≤ 8 do throwError "Expected one to eight definitions"
    let mut entries : Array Json := #[]
    for j in names do
      let n := (← fromDecoded j.getStr?).toName
      entries := entries.push (← readDocumentDefinition n)
    let result := Json.mkObj [("schema", toJson (1 : Nat)), ("format", toJson "leanduet.definition-reading"),
      ("entries", Json.arr entries)]
    logInfo m!"LEANDUET_JSON:{result.compress}"

/-- Compare theorem statements, not proof values (which are proof irrelevant).
    Match universe parameters positionally; a negative result is not a
    decision of logical inequivalence. -/
def compareTheoremStatements (a b : Name) : MetaM Bool := do
  let .thmInfo x ← getConstInfo a | throwError "Expected a theorem"
  let .thmInfo y ← getConstInfo b | throwError "Expected a theorem"
  if x.levelParams.length != y.levelParams.length then return false
  let rhs := y.type.instantiateLevelParams y.levelParams (x.levelParams.map Level.param)
  isDefEq x.type rhs

elab "#duet_compare_statements " a:ident b:ident : command => do
  liftTermElabM do
    let same ← compareTheoremStatements a.getId b.getId
    let result := Json.mkObj [
      ("schema", toJson (1 : Nat)),
      ("left", toJson a.getId.toString),
      ("right", toJson b.getId.toString),
      ("statementDefEq", toJson same)]
    logInfo m!"LEANDUET_JSON:{result.compress}"

/-- Batch all statement checks in the imported environment used for the
    projections. Projection limits do not change the axiom audit. -/
elab "#duet_benchmark " ns:ident,+ : command => do
  liftTermElabM do
    let names := ns.getElems.map Syntax.getId
    unless 2 ≤ names.size && names.size ≤ 4 do throwError "Expected two to four names"
    let env ← getEnv
    let mut cases := #[]
    let mut pairs := #[]
    for n in names, i in [:names.size] do
      let .thmInfo thm ← getConstInfo n | throwError "Expected a theorem"
      let some idx := env.getModuleIdxFor? n | throwError "Expected an imported theorem"
      let axioms ← Lean.collectAxioms n
      let projection ← try
        let (tree, _) ← recursiveProofNode thm.value "proof" 64 384 true
        let (term, _) ← (checkedEncode thm.value).run 96000
        pure (Json.mkObj [("root", tree), ("term", term)])
      catch err =>
        pure (Json.mkObj [("unavailable", toJson (← err.toMessageData.toString))])
      cases := cases.push (Json.mkObj [
        ("declaration", toJson n.toString), ("module", toJson env.header.moduleNames[idx]!.toString),
        ("universes", Json.arr (thm.levelParams.toArray.map encodeName)),
        ("statement", (← (checkedEncode thm.type).run 24000).1),
        ("axioms", toJson (axioms.map Name.toString)), ("projection", projection)])
      for j in [i+1:names.size] do
        let m := names[j]!
        pairs := pairs.push (Json.mkObj [("left", toJson n.toString), ("right", toJson m.toString),
          ("statementDefEq", toJson (← compareTheoremStatements n m))])
    let result := Json.mkObj [("schema", toJson (1 : Nat)), ("cases", Json.arr cases),
      ("pairs", Json.arr pairs)]
    logInfo m!"LEANDUET_JSON:{result.compress}"

end LeanDuetExtract
