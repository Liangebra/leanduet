/-
Adapted read-only fixture from Nikolaos Nikolaou, Proof-space-similarity,
revision c8c2fcf8df475c804a4940b0325832962e6f2737, ProofDist/Gauss.lean (MIT).
Reduced imports and selected proof declarations; bodies unchanged.
MIT License

Copyright (c) 2026 Nikolaos Nikolaou

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
namespace PD.Gauss

open Finset

/-- Gauss's summation formula. -/
abbrev Claim : Prop := ∀ n : ℕ, (∑ i ∈ range (n + 1), i) * 2 = n * (n + 1)

-- @proof gauss/I
theorem I : Claim := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih]
    ring
-- @end

-- @proof gauss/I'
theorem Aux.step (n : ℕ) :
    (∑ i ∈ range (n + 1 + 1), i) * 2 = (∑ i ∈ range (n + 1), i) * 2 + 2 * (n + 1) := by
  rw [sum_range_succ]
  ring

theorem I' : Claim := fun n =>
  Nat.rec (motive := fun n => (∑ i ∈ range (n + 1), i) * 2 = n * (n + 1))
    (by simp)
    (fun n ih => by
      show (∑ i ∈ range (n + 1 + 1), i) * 2 = (n + 1) * (n + 1 + 1)
      rw [Aux.step, ih]; ring)
    n
-- @end

-- @proof gauss/Ialpha
theorem Ialpha : Claim := by
  intro m
  induction m with
  | zero => simp
  | succ m IH =>
    rw [sum_range_succ, add_mul, IH]
    ring
-- @end

-- @proof gauss/Gp
theorem Gp : Claim := by
  intro n
  have hrefl : ∑ i ∈ range (n + 1), (n - i) = ∑ i ∈ range (n + 1), i := by
    simpa using sum_range_reflect (fun i => i) (n + 1)
  calc (∑ i ∈ range (n + 1), i) * 2
      = ∑ i ∈ range (n + 1), i + ∑ i ∈ range (n + 1), (n - i) := by
        rw [hrefl, mul_two]
    _ = ∑ i ∈ range (n + 1), (i + (n - i)) := sum_add_distrib.symm
    _ = ∑ _i ∈ range (n + 1), n :=
        sum_congr rfl fun i hi => add_tsub_cancel_of_le (by have := mem_range.mp hi; omega)
    _ = n * (n + 1) := by rw [sum_const, card_range, smul_eq_mul, Nat.mul_comm]
-- @end


end PD.Gauss

