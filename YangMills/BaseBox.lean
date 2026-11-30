import Mathlib
import YangMills.CombinedFlow

/-!
# A longer base box (Proposition `ly:prop:basebox`)

The orbit bound `(A)` uses the base box `T_* = 1012`. With the base box `2^k T_*` the orbit
bound `(A_k)` gives the gap with the time scale `τ_k = 2^k τ`, and the columns `J = k` of the
third table of Proposition `ly:prop:Rtails` (`combrow1`, ..., `combrow9` in
`YangMills.CombinedFlow`) prove `(A_k)` for `1/3 < β ≤ B_k`; for `k = 9`, `B_9 = 0.3626`.

* `base_box`, `step_box` : `2^k T_* = 2024 · 2^(k-1)` for `k ≥ 1`, and `2^(k+1) T_* = 2024 · 2^k`.
* `four_dvd` : `4` divides `2^k T_*`.
* `tau_scale` : `T_* 2^n ≤ N τ` gives `2^k T_* 2^n ≤ N (2^k τ)`.
* `one_step`, `one_step_log` : `0.3626 · 3π²/11 < 0.98 < 0.86 + log 2`, so the orbit of every
  `β ≤ 0.3626` has one step.
* `base_rung` : `10⁻⁷ · 2^(1-k) ≤ 10⁻⁷ < 3.36 · 10⁻⁵`.
* `rise_small` : `Y₀ ≥ 0` and `Y₁ < 10⁻⁷ · 2^(-k)` give `(Y₁ - Y₀)₊ < 1.664 · 10⁻⁴`.
* `gap_k9` : `4 · 2⁹ = 2048`, the factor in `Δ₉ = log(63/32)/(2048 τ)`.
-/

namespace YangMills.BaseBox

/-- The base box `2^k T_*`, `k ≥ 1`, is the box `T_{k-1} = 2024 · 2^(k-1)` of the tails. -/
theorem base_box (k : ℕ) (hk : 1 ≤ k) : 1012 * 2 ^ k = 2024 * 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  ring

/-- The box of the first step from the base box `2^k T_*` is `T_k = 2024 · 2^k`. -/
theorem step_box (k : ℕ) : 1012 * 2 ^ (k + 1) = 2024 * 2 ^ k := by
  rw [pow_succ]; ring

/-- Four divides every base box `2^k T_*`. -/
theorem four_dvd (k : ℕ) : 4 ∣ 1012 * 2 ^ k :=
  Dvd.dvd.mul_right (by norm_num) _

/-- The time scale of the gap scales with the base box. -/
theorem tau_scale (k n : ℕ) (T N τ : ℝ) (h : T * 2 ^ n ≤ N * τ) :
    2 ^ k * T * 2 ^ n ≤ N * (2 ^ k * τ) := by
  have h2 : (0 : ℝ) ≤ 2 ^ k := by positivity
  calc 2 ^ k * T * 2 ^ n = 2 ^ k * (T * 2 ^ n) := by ring
    _ ≤ 2 ^ k * (N * τ) := mul_le_mul_of_nonneg_left h h2
    _ = N * (2 ^ k * τ) := by ring

/-- `ℓ(β) ≤ 3π²β/11 < 0.98` for `β ≤ 0.3626`. -/
theorem one_step : (3626 / 10000 : ℝ) * (3 * Real.pi ^ 2 / 11) < 98 / 100 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d4
  have h2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by gcongr
  nlinarith

/-- `0.98 < 0.86 + log 2`, so `ℓ(β) < ℓ(1/3) + log 2` and the orbit has one step. -/
theorem one_step_log : (98 / 100 : ℝ) < 86 / 100 + Real.log 2 := by
  have := Real.log_two_gt_d9
  linarith

/-- The base rung on the box `2^k T_*`, `k ≥ 1`: `10⁻⁷ · 2^(1-k) ≤ 10⁻⁷ < 3.36 · 10⁻⁵`. -/
theorem base_rung (k : ℕ) :
    (1 / 10 ^ 7 : ℝ) * (1 / 2) ^ (k - 1) ≤ 1 / 10 ^ 7 ∧ (1 / 10 ^ 7 : ℝ) < 336 / 10 ^ 7 := by
  refine ⟨?_, by norm_num⟩
  have h : ((1 : ℝ) / 2) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) ≤ 1 / 10 ^ 7 := by norm_num
  calc (1 / 10 ^ 7 : ℝ) * (1 / 2) ^ (k - 1) ≤ 1 / 10 ^ 7 * 1 := mul_le_mul_of_nonneg_left h h0
    _ = 1 / 10 ^ 7 := by ring

/-- **The single rise.** If `Y₀ ≥ 0` and `Y₁ < 10⁻⁷ · 2^(-k)`, then `(Y₁ - Y₀)₊ < 1.664 · 10⁻⁴`,
the constant of `(A)`. -/
theorem rise_small (k : ℕ) (Y₀ Y₁ : ℝ) (h0 : 0 ≤ Y₀) (h1 : Y₁ < 1 / 10 ^ 7 * (1 / 2) ^ k) :
    max (Y₁ - Y₀) 0 < 1664 / 10 ^ 7 := by
  have h : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hY : Y₁ < 1 / 10 ^ 7 := by
    calc Y₁ < 1 / 10 ^ 7 * (1 / 2) ^ k := h1
      _ ≤ 1 / 10 ^ 7 * 1 := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 1 / 10 ^ 7 := by ring
  exact max_lt (by linarith) (by norm_num)

/-- `4 · 2⁹ = 2048`: with `k = 9` the gap is `log(63/32)/(2048 τ)`. -/
theorem gap_k9 : (4 : ℝ) * 2 ^ 9 = 2048 := by norm_num

end YangMills.BaseBox
