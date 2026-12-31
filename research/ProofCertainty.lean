import Std

/-! Certain claims across finite alignments. Claims are atomic identifiers.
A model contains the facts of one alignment and respects every implication.
The executable checker uses only membership and forward chaining. -/

namespace ProofCertainty

abbrev Facts := List String
abbrev Rule := Facts × String
abbrev Program := List Rule

def Model (rs : Program) (facts : Facts) (m : String → Prop) : Prop :=
  (∀ a ∈ facts, m a) ∧ (∀ r ∈ rs, (∀ a ∈ r.1, m a) → m r.2)

def step (rs : Program) (s : Facts) : Facts :=
  s ++ (rs.filter (fun r => r.1.all (fun a => decide (a ∈ s)))).map Prod.snd

theorem mem_step {rs : Program} {s : Facts} {a : String} :
    a ∈ step rs s ↔ a ∈ s ∨ ∃ r ∈ rs, (∀ b ∈ r.1, b ∈ s) ∧ r.2 = a := by
  simp [step, List.mem_map, List.mem_filter, List.all_eq_true, and_assoc]

def run (rs : Program) (s : Facts) : Nat → Facts
  | 0 => s
  | n+1 => run rs (step rs s) n

theorem sound {rs : Program} {m : String → Prop} (n : Nat) (s : Facts)
    (h : Model rs s m) : ∀ a ∈ run rs s n, m a := by
  induction n generalizing s with
  | zero => exact h.1
  | succ n ih =>
    apply ih
    refine ⟨?_, h.2⟩
    intro a ha
    rcases mem_step.mp ha with old | ⟨r, hr, pre, rfl⟩
    · exact h.1 a old
    · exact h.2 r hr (fun b hb => h.1 b (pre b hb))

def missing (rs : Program) (s : Facts) : Facts :=
  (rs.map Prod.snd).filter (fun a => decide (a ∉ s))

theorem progress {rs : Program} {s : Facts} (h : ¬ step rs s ⊆ s) :
    (missing rs (step rs s)).length < (missing rs s).length := by
  have sub : (missing rs (step rs s)).Sublist (missing rs s) := by
    have eq : missing rs (step rs s) =
        (missing rs s).filter (fun a => decide (a ∉ step rs s)) := by
      unfold missing
      rw [List.filter_filter]
      apply congrArg (fun f => List.filter f (rs.map Prod.snd))
      funext a
      by_cases ha : a ∈ s
      · have hin : a ∈ step rs s := mem_step.mpr (.inl ha)
        simp [ha, hin]
      · simp [ha]
    rw [eq]
    exact List.filter_sublist
  apply Nat.lt_of_not_ge
  intro le
  have eq := sub.eq_of_length_le le
  apply h
  intro a ha
  by_cases old : a ∈ s
  · exact old
  · have hm : a ∈ missing rs s := by
      rcases mem_step.mp ha with earlier | ⟨r, hr, _, er⟩
      · exact (old earlier).elim
      · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, er⟩, by simpa using old⟩
    rw [← eq] at hm
    exact (of_decide_eq_true (List.mem_filter.mp hm).2 ha).elim

theorem retained (rs : Program) (s : Facts) (n : Nat) : s ⊆ run rs s n := by
  induction n generalizing s with
  | zero => exact fun _ h => h
  | succ n ih => exact fun _ h => ih (step rs s) (mem_step.mpr (.inl h))

theorem closed (rs : Program) (s : Facts) (n : Nat)
    (fuel : (missing rs s).length ≤ n) :
    Model rs s (fun a => a ∈ run rs s n) := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun _ ha => ha, ?_⟩
    intro r hr _
    change r.2 ∈ s
    by_cases ha : r.2 ∈ s
    · exact ha
    · have hm : r.2 ∈ missing rs s :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, by simpa using ha⟩
      have := List.length_pos_of_mem hm
      omega
  | succ n ih =>
    by_cases stable : step rs s ⊆ s
    · have fixed : Model rs s (fun a => a ∈ s) :=
        ⟨fun _ ha => ha, fun r hr pre => stable (mem_step.mpr (.inr ⟨r, hr, pre, rfl⟩))⟩
      refine ⟨fun _ ha => retained rs s _ ha, ?_⟩
      intro r hr pre
      exact retained rs s _ (fixed.2 r hr (fun a ha => sound _ s fixed a (pre a ha)))
    · have less := progress stable
      have next := ih (step rs s) (by omega)
      exact ⟨fun _ ha => next.1 _ (mem_step.mpr (.inl ha)), next.2⟩

def closure (rs : Program) (s : Facts) := run rs s rs.length

theorem closure_iff (rs : Program) (s : Facts) (a : String) :
    a ∈ closure rs s ↔ ∀ m, Model rs s m → m a := by
  constructor
  · exact fun ha m hm => sound _ s hm a ha
  · intro h
    have bound : (missing rs s).length ≤ rs.length := by
      unfold missing
      apply Nat.le_trans (List.length_filter_le _ (rs.map Prod.snd))
      simp
    exact h _ (closed rs s _ bound)

-- Filter the first closure only as a finite list of candidates.
-- Lists represent sets by membership. Empty input licenses no claim.
def certain (rs : Program) : List Facts → Facts
  | [] => []
  | s :: ss => (closure rs s).filter (fun a => ss.all (fun t => decide (a ∈ closure rs t)))

def Justified (rs : Program) (rows : List Facts) (a : String) : Prop :=
  rows ≠ [] ∧ ∀ s ∈ rows, ∀ m, Model rs s m → m a

theorem certain_iff (rs : Program) (rows : List Facts) (a : String) :
    a ∈ certain rs rows ↔ Justified rs rows a := by
  cases rows with
  | nil => simp [certain, Justified]
  | cons s ss =>
    simp [certain, Justified, List.all_eq_true, closure_iff]

-- Inclusion of any proposed report is equivalent to soundness.
theorem greatest (rs : Program) (rows : List Facts) (report : Facts) :
    report ⊆ certain rs rows ↔ ∀ a ∈ report, Justified rs rows a := by
  exact ⟨fun h a ha => (certain_iff rs rows a).mp (h ha),
         fun h a ha => (certain_iff rs rows a).mpr (h a ha)⟩

theorem refinement (rs : Program) (xs ys : List Facts) (sub : ys ⊆ xs) (live : ys ≠ []) :
    certain rs xs ⊆ certain rs ys := by
  intro a ha
  exact (certain_iff rs ys a).mpr ⟨live, fun s hs =>
    ((certain_iff rs xs a).mp ha).2 s (sub hs)⟩

-- Two occurrences, one producer. Only mixing incompatible rows derives "both".
def exampleRules : Program :=
  [(["left"], "producer"), (["right"], "producer"), (["left", "right"], "both")]

example : "producer" ∈ certain exampleRules [["left"], ["right"]] := by decide
example : "both" ∉ certain exampleRules [["left"], ["right"]] := by decide
example : "producer" ∉ closure exampleRules [] := by decide
example : "both" ∈ closure exampleRules ["left", "right"] := by decide

end ProofCertainty
