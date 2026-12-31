import Lean

namespace LeanDuet.Dependent
universe u

/-- A semantic context is a type of environments. Its propositions and
    object types are families over that context. This is a shallow model:
    it does not claim completeness for Lean's full dependent type theory. -/
abbrev Family (Γ : Type u) := Γ → Type u
abbrev Predicate (Γ : Type u) := Γ → Prop
abbrev Section {Γ : Type u} (A : Family Γ) := (γ : Γ) → A γ

/-- Context extension by an object or a hypothesis, respectively. -/
abbrev Extend {Γ : Type u} (A : Family Γ) := Sigma A
abbrev Assume {Γ : Type u} (P : Predicate Γ) := Subtype P

inductive Narrative : (Γ : Type u) → Predicate Γ → Type (u+1) where
  | known {Γ : Type u} {P : Predicate Γ} :
      ((γ : Γ) → P γ) → Narrative Γ P
  | hyp {Γ : Type u} {P : Predicate Γ} :
      Narrative (Assume P) (fun γ => P γ.val)
  | pull {Γ Δ : Type u} {P : Predicate Γ} :
      (f : Δ → Γ) → Narrative Γ P → Narrative Δ (fun δ => P (f δ))
  | impI {Γ : Type u} {P Q : Predicate Γ} :
      Narrative (Assume P) (fun γ => Q γ.val) →
      Narrative Γ (fun γ => P γ → Q γ)
  | impE {Γ : Type u} {P Q : Predicate Γ} :
      Narrative Γ (fun γ => P γ → Q γ) → Narrative Γ P → Narrative Γ Q
  | allI {Γ : Type u} {A : Family Γ} {P : (γ : Γ) → A γ → Prop} :
      Narrative (Extend A) (fun s => P s.1 s.2) →
      Narrative Γ (fun γ => ∀ a : A γ, P γ a)
  | allE {Γ : Type u} {A : Family Γ} {P : (γ : Γ) → A γ → Prop} :
      Narrative Γ (fun γ => ∀ a : A γ, P γ a) →
      (w : Section A) → Narrative Γ (fun γ => P γ (w γ))
  | exI {Γ : Type u} {A : Family Γ} {P : (γ : Γ) → A γ → Prop} :
      (w : Section A) → Narrative Γ (fun γ => P γ (w γ)) →
      Narrative Γ (fun γ => ∃ a : A γ, P γ a)
  | exE {Γ : Type u} {A : Family Γ} {P : (γ : Γ) → A γ → Prop} {Q : Predicate Γ} :
      Narrative Γ (fun γ => ∃ a : A γ, P γ a) →
      Narrative (Subtype (fun s : Extend A => P s.1 s.2)) (fun s => Q s.val.1) →
      Narrative Γ Q
  | transport {Γ : Type u} {A : Family Γ} {B : (γ : Γ) → A γ → Prop}
      {x y : Section A} :
      Narrative Γ (fun γ => x γ = y γ) →
      Narrative Γ (fun γ => B γ (x γ)) → Narrative Γ (fun γ => B γ (y γ))

def compile {Γ : Type u} {P : Predicate Γ} (d : Narrative Γ P) : (γ : Γ) → P γ :=
  match d with
  | .known h => h
  | .hyp => fun γ => γ.property
  | .pull f p => fun δ => compile p (f δ)
  | .impI b => fun γ h => compile b ⟨γ,h⟩
  | .impE f a => fun γ => compile f γ (compile a γ)
  | .allI b => fun γ a => compile b ⟨γ,a⟩
  | .allE f w => fun γ => compile f γ (w γ)
  | .exI w p => fun γ => ⟨w γ, compile p γ⟩
  | .exE s b => fun γ => Exists.elim (compile s γ) (fun a h => compile b ⟨⟨γ,a⟩,h⟩)
  | @Narrative.transport _ _ B _ _ e p => fun γ =>
      Eq.mp (congrArg (B γ) (compile e γ)) (compile p γ)

/-- Sequential composition: establish a fact and extend the context for
    the continuation. This is the cut rule in the semantic context model. -/
def establish {Γ : Type u} {P Q : Predicate Γ}
    (step : Narrative Γ P)
    (continuation : Narrative (Assume P) (fun γ => Q γ.val)) :
    Narrative Γ Q :=
  .impE (P := P) (.impI continuation) step

theorem establish_sound {Γ : Type u} {P Q : Predicate Γ}
    (step : Narrative Γ P)
    (continuation : Narrative (Assume P) (fun γ => Q γ.val)) (γ : Γ) :
    compile (establish step continuation) γ =
      compile continuation ⟨γ, compile step γ⟩ := rfl

/-- An independently solvable cut: the intermediate proposition and the
    continuation are fixed, but evidence for the intermediate proposition is
    not supplied yet. The type of the original target is never changed.
    A plan is data, not evidence that its target holds. -/
structure OpenCut (Γ : Type u) (Q : Predicate Γ) where
  intermediate : Predicate Γ
  continuation : Narrative (Assume intermediate) (fun γ => Q γ.val)

/-- Discharge the open obligation using a proof in the exact context. -/
def OpenCut.discharge {Γ : Type u} {Q : Predicate Γ}
    (plan : OpenCut Γ Q) (proof : Narrative Γ plan.intermediate) :
    Narrative Γ Q :=
  establish proof plan.continuation

theorem OpenCut.discharge_sound {Γ : Type u} {Q : Predicate Γ}
    (plan : OpenCut Γ Q) (proof : Narrative Γ plan.intermediate) (γ : Γ) :
    compile (plan.discharge proof) γ =
      compile plan.continuation ⟨γ, compile proof γ⟩ := rfl

/-- Move an open cut along a context substitution, preserving both the
    intermediate obligation and the original target. -/
def OpenCut.reindex {Γ Δ : Type u} {Q : Predicate Γ}
    (plan : OpenCut Γ Q) (σ : Δ → Γ) :
    OpenCut Δ (fun δ => Q (σ δ)) :=
  { intermediate := fun δ => plan.intermediate (σ δ)
    continuation := .pull
      (fun (d : Assume (fun δ : Δ => plan.intermediate (σ δ))) =>
        (⟨σ d.val, d.property⟩ : Assume plan.intermediate))
      plan.continuation }

theorem OpenCut.reindex_discharge {Γ Δ : Type u} {Q : Predicate Γ}
    (plan : OpenCut Γ Q) (σ : Δ → Γ)
    (proof : Narrative Γ plan.intermediate) (δ : Δ) :
    compile ((plan.reindex σ).discharge (.pull σ proof)) δ =
      compile (plan.discharge proof) (σ δ) := rfl

-- The cut plan is valid independently of the proof that fills it.
def diagonalCut : OpenCut Nat (fun n => n = n ∧ n = n) :=
  { intermediate := fun n => n = n
    continuation := .known (fun γ => ⟨γ.property, γ.property⟩) }

example (n : Nat) : n = n ∧ n = n :=
  compile (diagonalCut.discharge (.known (fun _ => rfl))) n

example (n : Nat) : n + 1 = n + 1 ∧ n + 1 = n + 1 :=
  compile ((diagonalCut.reindex (fun k : Nat => k+1)).discharge
    (.known (fun _ => rfl))) n

/-- A context extension has a canonical section once the intermediate
    proposition is proved. Its projection is the identity. -/
def extendWithFact {Γ : Type u} {P : Predicate Γ} (d : Narrative Γ P) :
    Γ → Assume P :=
  fun γ => ⟨γ, compile d γ⟩

theorem extension_projection {Γ : Type u} {P : Predicate Γ}
    (d : Narrative Γ P) (γ : Γ) : (extendWithFact d γ).val = γ := rfl

/-- A witness is a section together with its own dependent proof obligation. -/
structure CertifiedWitness {Γ : Type u} (A : Family Γ) (P : (γ : Γ) → A γ → Prop) where
  witness : Section A
  evidence : Narrative Γ (fun γ => P γ (witness γ))

def CertifiedWitness.close {Γ : Type u} {A : Family Γ} {P : (γ : Γ) → A γ → Prop}
    (w : CertifiedWitness A P) : Narrative Γ (fun γ => ∃ a : A γ, P γ a) :=
  .exI w.witness w.evidence

/-- Changing the witness requires evidence for the new fibre, not merely
    another object of the same carrier type. -/
def CertifiedWitness.replace {Γ : Type u} {A : Family Γ} {P : (γ : Γ) → A γ → Prop}
    (_old : CertifiedWitness A P) (w : Section A)
    (proof : Narrative Γ (fun γ => P γ (w γ))) : CertifiedWitness A P :=
  ⟨w, proof⟩

theorem witnessReplacementSound {Γ : Type u} {A : Family Γ}
    {P : (γ : Γ) → A γ → Prop} (old : CertifiedWitness A P)
    (w : Section A) (p : Narrative Γ (fun γ => P γ (w γ))) (γ : Γ) :
    ∃ a : A γ, P γ a := compile (old.replace w p).close γ

def transportSection {Γ : Type u} {A : Family Γ} {B : (γ : Γ) → A γ → Type u}
    {x y : Section A} (e : (γ : Γ) → x γ = y γ)
    (s : (γ : Γ) → B γ (x γ)) : (γ : Γ) → B γ (y γ) :=
  fun γ => cast (congrArg (B γ) (e γ)) (s γ)

/-- Nondependent carrier equality is insufficient for an arbitrary witness change. -/
theorem witnessCounterexample : (0 : Nat) = 0 ∧ ¬ ((1 : Nat) = 0) := by decide

-- A genuinely dependent statement: for each natural number n, Fin (n+1) is inhabited.
def finWitness : CertifiedWitness (fun n : Nat => Fin (n+1)) (fun _ x => x.val = 0) :=
  ⟨fun n => ⟨0, Nat.zero_lt_succ n⟩, .known (fun _ => rfl)⟩

example (n : Nat) : ∃ x : Fin (n+1), x.val = 0 :=
  compile finWitness.close n

example : Narrative Unit (fun _ => ∀ n : Nat, n = n) :=
  .allI (.known (fun _ => rfl))

example (n : Nat) : ∃ x : Nat, x = n :=
  compile (.exI (A := fun _ : Nat => Nat) (P := fun γ x => x = γ)
    (fun γ => γ) (.known (fun _ => rfl))) n


/-- A context morphism extends by a dependent section over its source.
    This is the semantic model of a sequential, typed substitution tuple. -/
def extendMorphism {Γ Δ : Type u} {A : Family Γ}
    (σ : Δ → Γ) (a : (δ : Δ) → A (σ δ)) : Δ → Extend A :=
  fun δ => ⟨σ δ, a δ⟩

/-- Lift a substitution underneath a new dependent binder. -/
def liftMorphism {Γ Δ : Type u} {A : Family Γ} (σ : Δ → Γ) :
    Extend (fun δ => A (σ δ)) → Extend A :=
  fun d => ⟨σ d.1, d.2⟩

theorem extendMorphism_comp {Γ Δ Θ : Type u} {A : Family Γ}
    (σ : Δ → Γ) (a : (δ : Δ) → A (σ δ)) (τ : Θ → Δ) :
    (fun θ => extendMorphism σ a (τ θ)) =
      extendMorphism (fun θ => σ (τ θ)) (fun θ => a (τ θ)) := rfl

theorem liftMorphism_comp {Γ Δ Θ : Type u} {A : Family Γ}
    (σ : Δ → Γ) (τ : Θ → Δ) :
    (fun (s : Extend (fun θ => A (σ (τ θ)))) =>
      liftMorphism (A := A) σ (liftMorphism (A := fun δ => A (σ δ)) τ s)) =
      liftMorphism (A := A) (fun θ => σ (τ θ)) := rfl

/-- Pull a data-valued section back along a context morphism. -/
def pullSection {Γ Δ : Type u} {A : Family Γ}
    (a : Section A) (σ : Δ → Γ) : Section (fun δ => A (σ δ)) :=
  fun δ => a (σ δ)

def applySection {Γ : Type u} {A : Family Γ}
    {B : (γ : Γ) → A γ → Type u}
    (f : (γ : Γ) → (a : A γ) → B γ a)
    (a : Section A) : Section (fun γ => B γ (a γ)) :=
  fun γ => f γ (a γ)

/-- Reindexing commutes with dependent application on data, not merely
    on proof-irrelevant propositions. -/
theorem dependentApplication_comp {Γ Δ : Type u} {A : Family Γ}
    {B : (γ : Γ) → A γ → Type u}
    (f : (γ : Γ) → (a : A γ) → B γ a)
    (a : Section A) (σ : Δ → Γ) :
    pullSection (applySection f a) σ =
      applySection (B := fun δ x => B (σ δ) x)
        (fun δ x => f (σ δ) x) (pullSection a σ) := rfl

theorem compile_pull_comp {Γ Δ Θ : Type u} {P : Predicate Γ}
    (d : Narrative Γ P) (σ : Δ → Γ) (τ : Θ → Δ) :
    compile (.pull τ (.pull σ d)) =
      compile (.pull (fun θ => σ (τ θ)) d) := rfl

end LeanDuet.Dependent
