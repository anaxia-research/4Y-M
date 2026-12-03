import Mathlib

/-!
# Bhattacharjee's mirror inequality

Appendix S of the paper, Proposition S.2, for a finite list of positive eigenvalues of a
reflection-positive transfer matrix: the trace of `T ^ ((s + t) / 2)` is at most the geometric
mean of the traces of `T ^ s` and `T ^ t`, so `t ↦ log Tr T ^ t` is midpoint convex. The
inequality compares boxes of different lengths at one coupling; it does not change the coupling.
-/

namespace YangMills.Mirror

open Finset

theorem mirror_sq {ι : Type*} (S : Finset ι) (lam : ι → ℝ) (hlam : ∀ i ∈ S, 0 < lam i)
    (s t : ℝ) :
    (∑ i ∈ S, lam i ^ ((s + t) / 2)) ^ 2 ≤ (∑ i ∈ S, lam i ^ s) * ∑ i ∈ S, lam i ^ t := by
  have key : ∀ i ∈ S, lam i ^ ((s + t) / 2) = lam i ^ (s / 2) * lam i ^ (t / 2) := by
    intro i hi
    rw [← Real.rpow_add (hlam i hi)]
    congr 1
    ring
  have hs : ∀ i ∈ S, (lam i ^ (s / 2)) ^ 2 = lam i ^ s := by
    intro i hi
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hlam i hi))]
    norm_num
  have ht : ∀ i ∈ S, (lam i ^ (t / 2)) ^ 2 = lam i ^ t := by
    intro i hi
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (hlam i hi))]
    norm_num
  rw [sum_congr rfl key, ← sum_congr rfl hs, ← sum_congr rfl ht]
  exact sum_mul_sq_le_sq_mul_sq S _ _

end YangMills.Mirror
