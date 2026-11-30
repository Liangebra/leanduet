import Sample.Support

namespace Sample

def coreMarker : Prop := True

theorem importedIdentity (P : Prop) (h : P) : P := by
  exact h

theorem importedHave (P : Prop) (h : P) : P := by
  have hIntermediate : P := h
  exact hIntermediate

theorem importedDataLet (n : Nat) : n + 1 = n + 1 := by
  let value := n + 1
  exact Eq.refl value

theorem excludedMiddleUsingDecidable (P : Prop) [Decidable P] : P ∨ ¬ P := by
  by_cases hP : P
  · exact Or.inl hP
  · exact Or.inr hP

theorem importedIdentityViaHelper (P : Prop) (h : P) : P := identityLemma P h

end Sample
