import Mathlib.Topology.Compactness.Compact

-- Mathlib v4.19 lacks CompactSpace.nonempty_sInter.
theorem CompactSpace.nonempty_sInter {X : Type} [TopologicalSpace X]
    [CompactSpace X] {F : Set (Set X)} (closed : ∀ U ∈ F, IsClosed U)
    (finiteInter : ∀ Q ⊆ F, Q.Finite → (⋂₀ Q).Nonempty) :
    (⋂₀ F).Nonempty := by
  have h := isCompact_univ.inter_iInter_nonempty (fun U : F => (U : Set X))
    (fun U => closed U U.property)
  have fin : ∀ s : Finset F, (Set.univ ∩ ⋂ U ∈ s, (U : Set X)).Nonempty := by
    intro s
    obtain ⟨x, hx⟩ := finiteInter (Subtype.val '' (s : Set F))
      (by rintro _ ⟨U, _, rfl⟩; exact U.property) (s.finite_toSet.image _)
    refine ⟨x, Set.mem_univ _, Set.mem_iInter.mpr fun U => Set.mem_iInter.mpr fun hU => ?_⟩
    exact Set.mem_sInter.mp hx U ⟨U, hU, rfl⟩
  obtain ⟨x, _, hx⟩ := h fin
  exact ⟨x, Set.mem_sInter.mpr fun U hU => Set.mem_iInter.mp hx ⟨U, hU⟩⟩
