-- Appended after the two declarations emitted by the document compiler.
theorem alexander_cylinders_contradiction
    (I : Type) (X : I → Type) [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] (F : ∀ i, Set (Set (X i)))
    (hOpen : ∀ i U, U ∈ F i → IsOpen U)
    (hCover : ∀ p : (∀ j, X j), ∃ i U, U ∈ F i ∧ p i ∈ U)
    (hNoFiniteCover : ∀ i (S : Set (Set (X i))), S ⊆ F i → S.Finite →
      ¬ (∀ p : (∀ j, X j), ∃ U ∈ S, p i ∈ U)) : False := by
  let closed (i : I) : Set (Set (X i)) := {V | ∃ U ∈ F i, Uᶜ = V}
  have hClosed (i : I) : ∀ V ∈ closed i, IsClosed V := by
    rintro V ⟨U, hU, rfl⟩
    exact (hOpen i U hU).isClosed_compl
  have hFinite (i : I) : ∀ Q ⊆ closed i, Q.Finite → (⋂₀ Q).Nonempty := by
    intro Q hQ hQfinite
    let S : Set (Set (X i)) := (fun V => Vᶜ) '' Q
    have hS : S ⊆ F i := by
      rintro W ⟨V, hV, rfl⟩
      obtain ⟨U, hU, rfl⟩ := hQ hV
      simpa only [compl_compl] using hU
    obtain ⟨y, hy⟩ :=
      alexander_finite_intersection I X F hNoFiniteCover i S hS (hQfinite.image _)
    refine ⟨y, Set.mem_sInter.mpr ?_⟩
    intro V hV
    have hVc : Vᶜ ∈ S := ⟨V, hV, rfl⟩
    exact Classical.byContradiction (hy (Vᶜ) hVc)
  have each (i : I) : ∃ y : X i, y ∈ ⋂₀ closed i :=
    CompactSpace.nonempty_sInter (hClosed i) (hFinite i)
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice each
  have avoid (i : I) (U : Set (X i)) (hU : U ∈ F i) : ¬ p i ∈ U :=
    Set.mem_sInter.mp (hp i) (Uᶜ) ⟨U, hU, rfl⟩
  exact alexander_cover_contradiction I X (fun i U => U ∈ F i) p (hCover p) avoid
