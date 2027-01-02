import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

theorem preimageSwap (f : Nat → Nat) (S T : Set Nat) (x : Nat)
    (h : x ∈ f ⁻¹' (S ∩ T)) : x ∈ f ⁻¹' T ∩ f ⁻¹' S :=
  And.intro (And.right h) (And.left h)

theorem kernelSum {R M N : Type} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) (x y : M)
    (hx : f x = 0) (hy : f y = 0) : f (x + y) = 0 :=
  Eq.trans (map_add f x y) (Eq.trans (congrArg (· + f y) hx) (Eq.trans (zero_add (f y)) hy))

theorem subgroupQuotient {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (hx : x ∈ H) (hy : y ∈ H) : x * y⁻¹ ∈ H :=
  H.mul_mem hx (H.inv_mem hy)

theorem tripleContinuous {X : Type} [TopologicalSpace X] (f g k : X → X)
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous (k ∘ (g ∘ f)) :=
  hk.comp (hg.comp hf)

theorem compactTwice {X : Type} [TopologicalSpace X] (K : Set X) (f g : X → X)
    (hK : IsCompact K) (hf : Continuous f) (hg : Continuous g) :
    IsCompact (g '' (f '' K)) :=
  (hK.image hf).image hg

theorem operatorKernel {E : Type} [NormedAddCommGroup E] [Module ℝ E]
    (A B : E →L[ℝ] E) (x : E) (hx : A x = 0) : B (A x) = 0 :=
  Eq.trans (congrArg B hx) (map_zero B)
