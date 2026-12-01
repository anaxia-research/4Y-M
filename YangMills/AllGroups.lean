import Mathlib

/-!
# Every compact simple group (Section `ly:sec:allgroups`)

Arithmetic of Proposition `ly:prop:discG` and Theorem `ly:thm:allgroups`(iii) of the paper.
Checked with Lean 4.33.1 and Mathlib; only the standard axioms are used.

* `exp_r_sub_one_lt` : `e^{0.0026} - 1 < 0.00260339`.
* `sup_f_lt` : `2 (e^r - 1)/(2 - e^r) < 0.0052204` from the previous bound.
* `kappa_gt` : `1/(25 e^2) > 0.0054133`.
* `strong_coupling_T9` : `12288 · 0.0026 · 9^5 · 2^{-36} < 2.8·10^{-5} < 1/4097`.
* `ratio_lt_one` : `((T+1)/T)^5 / 16 < 1` for `T ≥ 2`, so `T^5 2^{-4T}` decreases.
-/

namespace YangMills.AllGroups

/-- `e^r - 1 < 0.00260339` at `r = 0.0026`, from the Taylor bound `Real.exp_bound'` with four terms. -/
theorem exp_r_sub_one_lt : Real.exp (26 / 10000) - 1 < 260339 / 10 ^ 8 := by
  have h := Real.exp_bound' (x := (26 / 10000 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem sup_f_lt (e : ℝ) (he : e - 1 < 260339 / 10 ^ 8) :
    2 * (e - 1) / (2 - e) < 52204 / 10 ^ 7 := by
  have h2 : 0 < 2 - e := by linarith
  rw [div_lt_iff₀ h2]
  nlinarith

theorem kappa_gt : (54133 : ℝ) / 10 ^ 7 < 1 / (25 * Real.exp 1 ^ 2) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem strong_coupling_T9 :
    (12288 : ℚ) * (26 / 10000) * 9 ^ 5 / 2 ^ 36 < 28 / 10 ^ 6 ∧ (28 : ℚ) / 10 ^ 6 < 1 / 4097 := by
  constructor <;> norm_num

theorem ratio_lt_one (T : ℕ) (hT : 2 ≤ T) : (((T : ℚ) + 1) / T) ^ 5 / 16 < 1 := by
  have hT' : (2 : ℚ) ≤ T := by exact_mod_cast hT
  have hpos : (0 : ℚ) < T := by linarith
  have h1 : ((T : ℚ) + 1) / T ≤ 3 / 2 := by
    rw [div_le_iff₀ hpos]; linarith
  have h0 : (0 : ℚ) ≤ ((T : ℚ) + 1) / T := by positivity
  have h3 : (((T : ℚ) + 1) / T) ^ 5 ≤ (3 / 2) ^ 5 := pow_le_pow_left₀ h0 h1 5
  have : ((3 : ℚ) / 2) ^ 5 < 16 := by norm_num
  have h16 : (0 : ℚ) < 16 := by norm_num
  rw [div_lt_one h16]
  linarith

end YangMills.AllGroups

#print axioms YangMills.AllGroups.exp_r_sub_one_lt
#print axioms YangMills.AllGroups.sup_f_lt
#print axioms YangMills.AllGroups.kappa_gt
#print axioms YangMills.AllGroups.strong_coupling_T9
#print axioms YangMills.AllGroups.ratio_lt_one
