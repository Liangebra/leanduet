# Semantic intermediate language

## Separate representations

LeanDuet currently has several representations, not a single completed bidirectional IR:

- lexical source IR: exact source fragments and editing metadata;
- elaborated occurrence tree: Lean terms, local contexts, types, paths and direct/indirect dependencies;
- surface formula AST and controlled proof-chain syntax: parsed input before elaboration;
- TMN / Dependent / Scoped Lean models: mathematical specifications of supported operations.

Do not conflate these. The bounded browser-to-ScopedSemantics projection below is a first typed fragment and test bridge; it is not a completed bidirectional IR. The wider integration target remains a versioned semantic IR whose occurrence identity is distinct from definitional equality and which retains source provenance. Language packs are concrete syntaxes, not extensions to the Lean kernel.

## Categorical basis

1. Fiore, Plotkin, Turi, Abstract Syntax and Variable Binding, LICS 1999: https://lics.siglog.org/1999/FiorePlotkinTuri-AbstractSyntaxandVa.html . Scope-indexed syntax with renaming/substitution and initial-algebra semantics.
2. Ahrens, Hirschowitz, Lafont, Maggesi, High-Level Signatures and Initial Semantics, CSL 2018: https://doi.org/10.4230/LIPIcs.CSL.2018.4 . Extensible signatures compatible with substitution.
3. Dybjer, Internal Type Theory, 1996: https://www.cse.chalmers.se/~peterd/papers/InternalTT.pdf . Contexts and substitutions, dependent families and comprehension.
4. Ranta, Grammatical Framework, JFP 2004: https://www.cambridge.org/core/journals/journal-of-functional-programming/article/grammatical-framework/09C4B3F43447ADDB0F632C64F195BC9C . One abstract syntax, multiple concrete grammars.
5. Aarne Ranta, Symbolic Informalization, 2026 preprint: https://arxiv.org/abs/2606.16893 . Dedukti/GF interlingual architecture.

## Implemented scope model

lean/Scoped.lean defines Term n with Fin n variables and binders whose bodies are in Term (n+1). Renaming lifts under binders; simultaneous substitution shifts inserted terms to avoid capture. The model states renaming identity/composition and identity substitution. The concrete families model defines reindexing, its identity/composition and the projection/eta equations for dependent context extension. These are small scope and context laws, not an initiality theorem, complete CwF formalization, or full Lean calculus.

The browser formula parser also produces a canonical scoped view using de Bruijn indices; it retains original names in the surface AST for display and source output. Alpha-equivalent bound names produce identical scoped views, while free names remain unresolved until Lean. The built-in unary spellings `Not P` and `¬ P` share one scoped form; this is a syntax alias, not general definitional equality. The general JS canonicalizer is not proved equivalent to the Lean model; the partial browser projection below is checked only on its stated fragment.

`lean/Scoped.lean` also defines a separate intrinsically typed fragment for
natural-number expressions and first-order propositions with equality,
conjunction, implication, and universal and existential quantification over
`Nat`. Its Lean denotation is preserved by simultaneous capture-avoiding
substitution; concrete regressions substitute through both universal and
existential binders. The denotation theorem states equality of `Prop` values.
In the existential case, witness transport gives an equivalence and Lean's
propositional extensionality turns that equivalence into the stated equality;
the theorem does not identify proof terms. Separately, the typed syntax erases
into the generic `Scoped.Term`, and a second theorem proves by syntactic
equality that this map commutes with substitution. This is an initial mathematical checkpoint
for Issue #10, but it is not a serialization or interpretation of the browser
AST or arbitrary Lean `Expr`. It excludes dependent object domains, general
predicates, constants, partial syntax and the full Lean type system. CI
compiles the model with the existing `lean/Scoped.lean` check.


## Browser formula projection to the typed scoped fragment

The browser exports `toScopedSemantics`, a partial structural map from a
closed surface formula to versioned JSON with an explicit context size and
de Bruijn indices. It accepts only explicit Nat binders, bound Nat variables, zero, addition,
equality, conjunction, implication, disjunction, negation, equivalence, truth,
falsity, and explicitly typed Nat existential binders. An unannotated binder, free
identifier or predicate, nonzero numeral, non-Nat quantifier or other
unsupported operator returns a coded `ScopedSemanticsError`; the
projection does not infer a domain or declaration identity.

The integration check independently lowers the returned versioned nodes into
`LeanDuet.ScopedSemantics.Formula` and the browser's original scoped AST into
generic `LeanDuet.Scoped.Term`. Lean checks erasure equality and that the
typed fragment's denotation is definitionally equivalent to the browser
renderer on nested universal and existential binders, alpha-renaming,
same-name shadowing, arithmetic, connectives, truth, and falsity. This is a
one-way, closed-formula regression bridge. It is not a general decoder, not a
natural-language or proof-route correspondence.

### Intuitionistic connectives in the typed fragment

The Lean model also includes `disj`, `neg` and `equiv`, interpreted as `∨`,
`→ False` and `↔` in Lean's proposition universe. The generic `denote_subst`
proof and the erasure-to-`LeanDuet.Scoped.Term` substitution proof cover these
constructors, including beneath quantifiers; a mixed quantified regression
replaces an outer variable while retaining the bound slot. This is a property
of the bounded Lean syntax and its interpretation, not a classical principle.

The browser's closed-formula and explicit local-Nat projections export
these constructors, and the IR integration lowers them independently into both
the typed syntax and its generic erasure. Free proposition names still need
typed declaration identities, and the projection does not resolve arbitrary
predicates, dependent domains, or natural-language proof routes.

### Composition of typed substitutions

The typed Nat/Prop fragment now proves variable-substitution identity and
composition for arithmetic expressions and formulas. Formula composition
lifts both substitutions beneath universal and existential binders, so
outer-slot replacement preserves the bound slot. Corresponding theorems show
that Lean denotation respects the composite substitution and that erasure
performs the same two-step update in the generic scope IR.

These are laws of the bounded syntax. They do not certify that an arbitrary
context map is a permutation, recover persistent identities from edited source,
or establish equivalence between unrestricted Lean expressions.

## Explicit local Nat contexts

A separate `toScopedSemanticsInContext` projection accepts an explicit finite
context of records `{id, name, type: "Nat"}`. The opaque stable `id` is kept
separate from the display name. Free names resolve only when exactly one
context record has that name; an unresolved or duplicate name is an error.
The context list is ordered oldest-to-newest, so the newest context object has
index 0 and every enclosing universal or existential binder shifts context indices outward.
A formula binder shadows a context display name through the parser's de Bruijn
scope, without changing the context object's identity.

This remains a partial structural projection. It does not resolve arbitrary
Lean declarations, proposition-valued local assumptions, dependent types, or
subtypes. The bounded `reindexScopedSemanticsContext` helper can reorder or
rename display labels only when the caller supplies exactly the same stable ids
and supported Nat types; it changes free-context indices by id and leaves
indices bound by formula quantifiers unchanged. It does not infer cross-edit
identity, add or remove objects, or treat a changed type as a reorder. The
projection's emitted context indices are checked against Lean's
`ScopedSemantics.denote` using an explicit environment, including a quantified binder
that shadows a context name. Browser smoke also loads and calls the module
through the local HTTP server; it is not yet exposed as an interactive editor
control.

The Lean integration also applies `substFormula` to formulas emitted by this projection and checks concrete commuting cases: replacing the older of two Nat objects while retaining the newer one, and replacing an outer object under universal and existential binders without capturing the bound variables. In these cases the substituted serialized syntax is definitionally the projection of the corresponding updated formula, and the `denote_subst` theorem applies to the emitted terms. These tests exercise specific inputs; they do not prove that the JavaScript projection preserves substitution for all formulas.

## Integration plan

The browser exposes versioned projections into the bounded Nat/Prop fragment for closed formulas, explicit local Nat contexts, and contexts obtained from a serialized Lean judgment. Object ids remain metadata distinct from de Bruijn references, and free display names resolve only when unique. Lean integration checks context indices and denotation against explicit environments; the judgment-backed case uses actual local slots and checks its formula against the selected Lean goal.

This remains a one-way partial projection. The judgment-backed path accepts only non-internal, non-let locals with exact type Nat and a supported display name. Its ids are derived from the declaration, judgment path, and context slot, so they identify a snapshot and are not persistent across edits. It relies on the Lean adapter's serialized same-environment round-trip record; JavaScript does not independently verify that record or prove that its lowering preserves meaning for every input. Proposition-valued local assumptions, dependent contexts, arbitrary Lean declarations, cross-edit identity reconciliation, and source provenance remain outside this bridge. Next, extend the bounded fragment with typed signatures and substitution laws that retain declaration identity, then connect the resulting nodes to native Lean Expr and align source regions. Do not claim end-to-end semantic correctness before those connections are established.

Regex is useful for lexical tokens and finite controlled phrase boundaries; a recursive parser is needed for nested formulas and binders. Plain LaTeX does not uniquely determine mathematical semantics; explicit typed annotations, context and user disambiguation are necessary. Lean LSP identifier completion and bounded proof search are complementary, not the same operation.

The controlled chain also admits explicit proof holes: `Establish h : $P$ | ?` and `Conclude | ?`. These lower to Lean `exact?` calls, not `sorry`. Every completed candidate is subject to the existing rebuilt-proof and structural checks, including rejection of references to the original theorem. Failure to solve a hole is an ordinary elaboration failure. No completeness or deterministic proof choice is claimed.

## Composition laws

Scoped.lean now also states mixed renaming/substitution equations and associativity of simultaneous substitution. Substitution arrows n → m are Fin n → Term m; their composition is substitution of the second arrow into the first. The direction is that of variable assignments (opposite to context maps Δ → Γ). Identity and associativity are stated for these arrows. This is the finite-context relative Kleisli construction for the scope syntax, not a claim of a typed category of all Lean terms or an initiality proof. CI checks these Lean proofs.

## Native judgment schema (version 1)

The on-demand #duet_ir command and /api/ir endpoint serialize the selected Lean judgment Γ ⊢ t : A. Context entries preserve declaration order, numeric local slots, structural names, binder mode, types and optional let values, including internal declarations. Terms use tagged arrays: bound (de Bruijn), local (slot), sort, const (structural name and universe instantiation), app, lambda, pi, let, nat, string, projection. Metadata is erased. Universe levels are structural; arbitrary-size literal naturals and numeric name components use decimal strings. An optional surface formula is elaborated as a proposition in the same local context and exported alongside its definitional equality result, not inferred from printed names. The browser validates constructor shape and lexical scope, not types. JSON is read-only, revision-local, and bounded; the encoder rejects unresolved metavariables and excessive depth/size. There is no external JSON import or source-provenance map yet. The native decoder is exercised internally in the original local context; see below. The source Lean environment remains necessary to interpret constants. This is the first bridge from the actual kernel representation, separate from the pedagogical occurrence tree and the surface AST.

### Formula-only proof sequences

The proof editor can switch to a formula-only surface syntax: one delimited LaTeX formula per line, optionally named for intermediate results. All earlier lines create typed proof holes; the last uses a `show` statement so that Lean must accept the proposition as the selected target. Generated intermediate names avoid supplied local names. The same structured steps and checked patch pipeline apply. No completeness or proof-choice guarantee is claimed.

### Initial natural-language set-theory fixture

The presentation formula grammar recognizes set union and intersection,
including `\cup` and `\cap`, at Lean core precedences 65 and 70. This keeps
`x ∈ A ∩ B` grouped as membership in the intersection. The aligned fixture in
`tests/fixtures/real-math-cases.json` pairs a Chinese proof sketch with its
selected goal, typed context and generated Lean declaration. It uses a small
predicate-set model with explicit `Membership` and `Inter` instances, so the
generated result compiles under the pinned Lean toolchain without another
Mathlib installation. This is a kernel-checked set argument, but it is not
evidence of broad Mathlib prose coverage; the topology example in
`tests/mathlib_integration.py` remains a separate adapter test.

In the commutativity fixture, the browser draft writes `And.intro hB hA`, while
the elaborated tree exposes the resulting conjunction as a constructor pair.
The integration test therefore aligns an actual projection node (`hx.right`)
and separately checks that the pair contains the two local results; it does not
assume that Lean's elaborated tree preserves the surface declaration spelling.

### Branch-local proof scopes

The natural draft accepts an explicit disjunction block, for example:

```text
分情况讨论 h，建立 hR : $R$
  左支 hp
    $R$ | f hp
  右支 hq
    $R$ | g hq
$R$ | hR
```

The source must be a uniquely named local declaration whose parsed type is a
binary disjunction. Nested blocks are parsed after removing the enclosing
branch indentation. Each arm is compiled in a forked proof scope with a
distinct local binding identity; sibling display names may coincide. Closing
an arm checks its common surface target, discharges local identities, and
returns only parent-context dependencies. The graph keeps both branch trees
and dependency sets, while the parent continuation refers to the case result.
An unfinished branch stays in the graph and prevents a complete Lean term
from being exported. If a parent continuation follows, the common result is
represented provisionally so later statements remain available in the graph
and carry an open dependency on that result. The continuation is never
rendered as an executable Lean term until the branch closes, and its final
surface proposition is still checked against the remaining goal. Branch-local
names remain unavailable after closure, including while another branch is
open.

This surface check is not Lean elaboration and does not decide arbitrary
typeclass or definitional-equality questions. The structured backend emits
nested `cases ... with` blocks for `Or`, then asks Lean to elaborate and trace
the parent result. Only that result is returned as a binding; branch-local
assumptions and intermediate declarations are not traced out of their scope.
The supported operation is binary disjunction elimination only, bounded to
eight nested splits and 64 nonblank surface lines. It does not provide general
inductive case analysis, contradiction, or unrestricted branching prose
parsing. Recomputing a case block is currently a full block evaluation;
branch-aware prefix caching remains future work.

At the top level and within a branch, supported ordinary inference lines may
now occur before, between, and after multiple case blocks. The evaluator
compiles each linear prefix as a continuation rather than prematurely treating
its last line as the theorem conclusion, extends the structured scope with
those local declarations, and then parses the next case block. The same
physical source-line addresses flow into the nested parser. If an earlier
linear segment contains an unresolved row, later case structure remains in the
graph but the combined draft stays incomplete. This composition does not
broaden the accepted sentence grammar, and nested case bodies are still
recomputed rather than incrementally reused.

### Named local-lemma return

The bounded draft accepts `local lemma h : $P$` (also `prove lemma` and
`局部引理` / `证明引理`) followed by an indented `proof` block. The lemma
statement is explicit, and the proof body runs in a child scope inheriting the
parent's object identities. Closing the block checks the child's declared
target, discharges child-local bindings, and returns only dependencies that
already existed in the parent together with the new proposition binding.
Sibling and enclosing proof scopes retain their own identities.

An unfinished proof keeps its claim and later parent rows in the graph as
open-dependent structure; it cannot export a Lean term. A structurally closed
body that uses an upstream open object remains a candidate with that dependency
marked open. The backend emits `have h : P := by ...` and its Lean check is
independent of browser closure. This operation requires an explicitly stated
lemma and supported child proof lines; it does not infer a useful lemma,
automatically choose a proof strategy, or establish informal fidelity. Nested
scope and source-size limits match the bounded goal operations. The whole
local-lemma block is currently recomputed after structural edits.

## Checked same-context round trip

The native decoder reconstructs all supported Expr constructors with exact structural names, universe levels, binder modes and local-slot identity. Each exported context type/value, selected term/type and optional formula is decoded in Lean, checked, compared with its original shape, and re-encoded to the identical JSON. The final decoded term must have a type definitionally equal to the decoded target. The returned roundTrip fields record these checks. This verifies individual exported judgments in their original context; it is not a general formal theorem, cross-project import, independent environment reconstruction, or a proof of the browser parser. No external JSON is executed or accepted by the API. The decoder rejects unknown constructors and out-of-scope slots. Encoding and round-trip checking share a bounded inspection budget.

## Fresh local-context verification

The checker now additionally discards the original local context and reconstructs the serialized telescope from scratch in the same Lean environment. Each declaration must be a type; let values must have the declared type. The decoder introduces fresh local identities, resolves the old numeric slots to these fresh variables and checks the reconstructed term and target. Abstracting both the original and rebuilt terms over their respective local variables must preserve shape (including the type). This is a fresh-context check, not an independent global environment import; the global constants and universe parameters still rely on the original Lean environment. Internal declaration flags are informational, not a complete serialization of Lean implementation-specific local-context metadata.

## Proof abstraction

The same ordered dependency closure used by the context inspector now supports a checked abstraction operation. Given Γ ⊢ t : P, retain the declarations referenced by t or P and close transitively through their types and let values. Wrap the term with lambda/let binders and the statement with Pi/let binders in reverse declaration order. Check the resulting closed judgment in an empty local context; reopen the binders to the original free-variable identities and require structural equality of both the selected term and proposition. For supported monomorphic imports-only documents, the preview is separately compiled as a standalone theorem, then the elaborated statement and proof shape are compared with the actual abstraction. Otherwise show a checked internal judgment with an explicit export limitation. This is a preview, not automatic refactoring or a theorem of minimal hypotheses. In particular, local definitions are not incorrectly generalized as unconstrained parameters, and proof irrelevance alone is not used as the structural comparison.

The local-scope view now separates direct `dependsOnType` edges from
`dependsOnValue` edges for local declarations; the existing `dependsOn`
field remains their union for compatibility. `usedInTerm` and `usedInType`
record direct syntactic occurrences in the selected term and target, while
`neededForContext` records the transitive telescope closure through both
declaration types and let values. These are distinct dependency views, not a
claim that every retained hypothesis is logically necessary.

Regression fixtures include a genuinely local let built in MetaM, distinct assumptions of the same type, the universe-polymorphic export limitation, and the browser preview's no-source-mutation contract.

## Checked factoring preview

After a standalone lemma has been certified, a new structural operation replaces the selected occurrence by an application of that lemma. Arguments are actual local identities from the dependency closure; let declarations are not passed as parameters. The lemma body must match the exact abstraction, not just its proposition. The resulting theorem type is checked, then both declarations are compiled independently, and the elaborated result is compared to the expected single-occurrence replacement. The rest of the proof is therefore preserved modulo the existing shape equivalence (alpha names, metadata and let flags). The two-theorem document is a preview only: the current single-theorem editor cannot yet adopt it as an editable project. Universe-polymorphic factoring and arbitrary preludes remain unsupported.

The export printer now requests explicit binder types, universe levels, coercions, proof arguments and non-notation syntax for both extracted terms and statements; the independent shape check is unchanged. On a mismatch the expected and actual canonical expressions are reported.

## Proof-refactoring counterexample

`tests/mathlib/ProofRefactorCounterexamples.lean` gives two compiling Mathlib
proofs of the same compact-image proposition. Both contexts contain distinct
`h1 h2 : IsCompact s`, while the selected subterm is
`IsCompact.image h2 hf`. The dependency view must retain `h2` and exclude
`h1`, even though their types coincide. A second proof binds that subterm to
a local `imageProof`; its elaborated occurrence tree contains a let node.
The Mathlib integration check compiles both declarations, compares their
statement types, and checks the two dependency closures. This is a concrete
counterexample to selecting proof dependencies by proposition type or
treating source-level factoring as proof-shape preservation. It does not
establish a general source-to-proof alignment or minimality theorem.

The same fixture now adds a dependent existential witness in `Fin (n + 1)`.
The integration compiles direct and local-let versions, checks that the local
let's value is `x` and its type depends on `n`, and confirms that the
`Exists.intro` closure retains `h2`, the predicate and witness context while
excluding same-typed `h1`. This is one checked dependent example, not a
general proof of dependency minimality.

A separate Mathlib fixture connects the bounded phrases for submodule
addition to `Submodule.add_mem`. It contains distinct same-typed premises
`h1 h2 : x ∈ S`; the selected candidate uses `h2`, and the graph retains
that object's identity while excluding unused `h1`. The pinned integration
compiles the browser-generated candidate and checks the required algebraic
instances. English, Chinese and Japanese aliases resolve to this declaration.
This is one explicitly curated concept link, not a general mathematical
ontology or semantic theorem retriever.


## Conservative candidate-choice migration across edits

The browser carries a selected candidate across a local alpha-renaming only
when the renamed references correspond to uniquely identified local
dependencies. The normalizer rewrites unqualified identifiers; dotted names
such as `Foo.image` remain unchanged. This prevents a local binder rename
from making a changed global theorem appear to be the same candidate. Because
the browser has no Lean name-resolution result for field notation, this rule
may drop a choice that could have been preserved safely with elaborated-name
evidence. It is a conservative source-level correspondence rule, not a proof
of semantic equivalence or a general bidirectional lens.

For element-operation requests, the supported candidate family now also has a
binder-normalized migration signature. It treats the request's element name
as a bound slot in the property and existential evidence, and includes the
universal goal and residual goal for an arbitrary-element reading. The graph
still checks the free local-object dependencies by reconciled identity before
carrying an explicit selection. Consequently a local request-binder rename can
preserve a choice when the supported operation family and its referenced
objects are unchanged; changing the condition, witness source, type, or
referenced object prevents migration. This is bounded to the current formula
grammar and candidate constructors. It is not Lean definitional equality,
mathematical equivalence, or a general bidirectional lens.

## Asynchronous Lean check result freshness

The browser associates a Lean check request with both the current editor
revision and a monotonically increasing request generation. Editing either
representation aborts the in-flight browser fetch, invalidates its generation
and releases the control for a new check. The generation and revision checks
remain authoritative if a transport still resolves an aborted request. A
browser regression deliberately resolves an old synthetic response after a
new request and verifies that the old result is not rendered. This is a UI
freshness guarantee only: the test response is synthetic, and browser abort
does not guarantee that the server stops a running Lean subprocess. The
backend still applies its existing 30-second subprocess timeout.

## Browser formula to native IR regression (Issue #10)

`tests/ir_integration.py` now drives the browser formula parser on nested
natural-number quantifiers, addition and equality. It checks the browser's
de Bruijn indices, emits a Lean theorem from the rendered formula, and uses
Lean's elaborator plus the native judgment round-trip checker to compare the
formula and theorem type. Cases cover distinct binder renaming and repeated
binder names in nested scopes; the latter must resolve to the innermost
binder. Native binder display names are erased before structural comparison,
while `matchesGoal` is still checked by Lean.

This is an executable regression on a narrow fragment. It does not prove that
the JavaScript parser implements `ScopedSemantics`, that all browser ASTs map
to native `Expr`, or that structural equality is general mathematical
equivalence. Free identifiers, dependent domains, partial formulas and other
unsupported grammar remain outside this test.


### Identity-preserving context reindexing

For the explicit Nat-context projection, ordered context records map unique
names to de Bruijn slots and retain stable ids as metadata. Reordering the same
records should reindex those slots; it should not substitute one mathematical
object for another. The map from old slots to new slots is supplied by the
caller. Only when that map is the permutation induced by the stable ids does it
represent an identity-preserving reorder; the Lean function does not check the
ids or prove bijectivity.

LeanDuet.ScopedSemantics.reindexFormula specializes substitution to variables.
The denotation theorem states how interpretation follows the supplied slot map.
The erasure theorem shows that the same map commutes with forgetting the typed
Nat/Prop annotations into the generic scope-indexed term language. The IR
integration test checks the browser projections before and after reordering
the same ids, compiles the formula reindexing and denotation equations, and
checks erasure through a quantifier binder.

The scoped fragment also proves identity and composition for context
reindexing. If two slot maps satisfy both pointwise inverse equations, a
round trip preserves the formula; an arbitrary map does not carry that
guarantee. A Lean regression exhibits the failure mode by mapping two distinct
slots to one and turning their equality into a reflexive equality. These laws
characterize the bounded syntax fragment, not the browser's persistent identity
matcher.

This bridge covers only explicit Nat contexts. It does not prove persistent
identity reconciliation, dependent-context reindexing, or a map from arbitrary
browser expressions to native Lean Expr.

## Source-range proof alignment sample (Issues #2 and #9)

The `submodule-addition-closure` entry in
`tests/fixtures/mathlib-cases.json` now contains a candidate mapping from an
explicit mathematical sentence to the selected Lean subterm
`S.add_mem h2 hy`. The fixture records half-open JavaScript UTF-16 ranges,
the named Lean declaration, invoked Mathlib rule, proof premises, claim
objects, their direct dependency union, and the expected context closure. A regression test
checks that both ranges still select the recorded text, that the Lean subterm
is unique within the declaration, and that the browser draft retains the
identities of `S`, `h2`, and `hy` while excluding same-typed `h1`.

The mapping deliberately targets `alignedNaturalProof`, which names `h2`.
The separate general prose says only that x and y belong to S; it does not
distinguish two same-typed witnesses `h1` and `h2`. The fixture records that
ambiguity rather than treating a successful Lean compilation as evidence that
the free prose selected `h2`. This is a curated candidate alignment awaiting
human review, not a general source-to-proof lens or a claim that prose entails
a unique proof term. The Lean counterexample file states its exact
Lean 4.19.0 and Mathlib v4.19.0 pins. The pinned Mathlib integration checks
the theorem and dependency closure; the Node regression checks span stability and browser
candidate identity. Neither test substitutes for a mathematician's review of
the prose-to-claim correspondence.

## Indexed derivations of the initial shared rule family

The existing Nat/Prop model now has a proof-context-indexed Derivation type.
HypSlot is a positional witness, retaining distinct hypotheses of identical
formula. The five shared equality/conjunction rules and implication
elimination have intrinsically indexed constructors; sound interprets each
constructor into Lean proofs. Route observations retain constructor tags and
hypothesis positions even when denotations are proof-irrelevant. This is a
mathematical specification in the existing fragment, not yet a decoder of
browser rule candidates or a general dependent proof IR. The next bridge
must validate object identities and types before constructing Derivation.
