/-
Copyright (c) 2026 Deep Bhattacharjee. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib

/-!
# Limits of two routes to the orbit bound

Arithmetic and elementary analysis behind Propositions `ly:prop:boundedorbit` and
`ly:prop:KPfails` and Remark `app:qhf:rem:sum` of the paper.

* `bounded_orbit`: if the pressure of the last rung of an orbit comes arbitrarily close to
  `log 2` (Proposition `ly:prop:fixedbox`, which is proved in the paper) while the base rung is
  at most `3.36e-5`, then the total rise along the orbit exceeds `0.6931`. So no reference map
  whose orbits reach every coupling in boundedly many steps satisfies the orbit bound.
* `half_le_exp`: `α/2 ≤ exp (6α) / (12 e)` for every real `α`.
* `kp_fails`: with the twelve unit cubes through a link, `K ≥ 48 u⁶ e^{6(α+d)}`, and
  `u ≥ 0.2925`, `d ≥ 13/2500` force `K > α/2` for every `α`: the local criterion fails.
* `act_lower`: the lower bound `b/(2 + √(4 + b²))` of Proposition `app:qhf:prop:act`(c) for
  `a_{1/2}(b)` (proved in the paper) is at least `0.2925` at `b = 32/25`; as `a_{1/2}` is
  increasing, the criterion fails for every `b ≥ 1.28`.
* `click_sum`: under the κ-cutoff with `κ ≥ 3π²/11`, steps of width at least `0.2575`, and the
  budget `2·10⁻³`, the sum of the excited weights along an orbit must stay below `3.93·10⁻³`.
-/

namespace YangMills.OrbitLimits

open Real

/-- `log 2 - 3.36·10⁻⁵ > 0.6931`. -/
theorem log_two_margin : (6931 : ℝ) / 10000 < Real.log 2 - 336 / 10 ^ 7 := by
  have h := Real.log_two_gt_d9
  norm_num at h ⊢
  linarith

/-- An orbit whose last rung has pressure arbitrarily close to `log 2` from below, and whose
base rung is at most `3.36·10⁻⁵`, has total rise above `0.6931`. -/
theorem bounded_orbit (Y0 C : ℝ) (hY0 : Y0 ≤ 336 / 10 ^ 7)
    (hlast : ∀ ε > 0, Real.log 2 - ε ≤ Y0 + C) : (6931 : ℝ) / 10000 < C := by
  have hle : Real.log 2 ≤ Y0 + C := by
    by_contra hcon
    have hcon' : Y0 + C < Real.log 2 := lt_of_not_ge hcon
    have := hlast ((Real.log 2 - (Y0 + C)) / 2) (by linarith)
    linarith
  have := log_two_margin
  linarith

/-- `α/2 ≤ e^{6α}/(12e)` for every real `α`, from `x ≤ e^{x-1}`. -/
theorem half_le_exp (α : ℝ) : α / 2 ≤ Real.exp (6 * α) / (12 * Real.exp 1) := by
  have h1 : 6 * α - 1 + 1 ≤ Real.exp (6 * α - 1) := Real.add_one_le_exp _
  have h2 : Real.exp (6 * α - 1) = Real.exp (6 * α) / Real.exp 1 := by
    rw [Real.exp_sub]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rw [h2] at h1
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ he] at h1
  nlinarith

/-- The constant of the twelve unit cubes beats the maximum of `(α/2) e^{-6α}`:
`48 · 0.2925⁶ · (1 + 6·13/2500) · 12 · e > 1`. -/
theorem cube_constant : 1 < 48 * ((2925 : ℝ) / 10000) ^ 6 * (1 + 6 * (13 / 2500)) *
    (12 * Real.exp 1) := by
  have h := Real.exp_one_gt_d9
  norm_num at h ⊢
  nlinarith

/-- At `b = 32/25 = 1.28` the lower bound `b/(2 + √(4 + b²))` for `a_{1/2}(b)` exceeds `0.2925`. -/
theorem act_lower : (2925 : ℝ) / 10000 ≤ (32 / 25) / (2 + Real.sqrt (4 + (32 / 25) ^ 2)) := by
  have h : Real.sqrt (4 + (32 / 25 : ℝ) ^ 2) ≤ Real.sqrt ((23746 / 10000 : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h
  have hs : 0 ≤ Real.sqrt (4 + (32 / 25 : ℝ) ^ 2) := Real.sqrt_nonneg _
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- The local criterion fails: if `K` is at least the contribution of the twelve unit cubes
through a link, `12 · 4u⁶ · e^{6(α+d)}`, with `u ≥ 0.2925` and `d ≥ 13/2500`, then `K > α/2`. -/
theorem kp_fails (α d u K : ℝ) (hd : 13 / 2500 ≤ d) (hu : 2925 / 10000 ≤ u)
    (hK : 12 * (4 * u ^ 6) * Real.exp (6 * (α + d)) ≤ K) : α / 2 < K := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hu0 : (0 : ℝ) ≤ 2925 / 10000 := by norm_num
  have hu6 : ((2925 : ℝ) / 10000) ^ 6 ≤ u ^ 6 := pow_le_pow_left₀ hu0 hu 6
  have hd6 : 1 + 6 * (13 / 2500) ≤ Real.exp (6 * d) := by
    have := Real.add_one_le_exp (6 * d)
    linarith
  have hsplit : Real.exp (6 * (α + d)) = Real.exp (6 * d) * Real.exp (6 * α) := by
    rw [← Real.exp_add]; ring_nf
  have hA : 0 < Real.exp (6 * α) := Real.exp_pos _
  -- c0 := 48 u^6 e^{6d} > 1/(12e)
  have hc : 1 < 48 * u ^ 6 * Real.exp (6 * d) * (12 * Real.exp 1) := by
    have h0 := cube_constant
    have hp : 0 ≤ 48 * ((2925 : ℝ) / 10000) ^ 6 := by positivity
    have step1 : 48 * ((2925 : ℝ) / 10000) ^ 6 * (1 + 6 * (13 / 2500)) ≤
        48 * u ^ 6 * Real.exp (6 * d) := by
      apply mul_le_mul (by linarith) hd6 (by norm_num) (by positivity)
    have h12 : 0 < 12 * Real.exp 1 := by positivity
    nlinarith
  have key : Real.exp (6 * α) / (12 * Real.exp 1) <
      12 * (4 * u ^ 6) * Real.exp (6 * (α + d)) := by
    rw [hsplit, div_lt_iff₀ (by positivity)]
    nlinarith
  have := half_le_exp α
  linarith

/-- Under the κ-cutoff with `κ ≥ 3π²/11` and steps `Δb ≥ 0.2575`, a sum of passage bounds
`Σ (2κ/e) Δb_i w_i ≤ 2·10⁻³` with `w_i ≥ 0` forces `Σ w_i < 3.93·10⁻³`. -/
theorem click_sum (n : ℕ) (κ : ℝ) (Δb w : ℕ → ℝ) (hκ : 3 * Real.pi ^ 2 / 11 ≤ κ)
    (hΔ : ∀ i, 2575 / 10000 ≤ Δb i) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i ∈ Finset.range n, 2 * κ / Real.exp 1 * Δb i * w i ≤ 2 / 1000) :
    ∑ i ∈ Finset.range n, w i < 393 / 100000 := by
  have hpi := Real.pi_gt_d2
  have he := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hκ0 : (2 : ℝ) < κ := by nlinarith
  -- each term is at least c * w i with c = 2κ·0.2575/e
  set c : ℝ := 2 * κ / Real.exp 1 * (2575 / 10000) with hc
  have hterm : ∀ i ∈ Finset.range n, c * w i ≤ 2 * κ / Real.exp 1 * Δb i * w i := by
    intro i _
    have hk : 0 ≤ 2 * κ / Real.exp 1 := by positivity
    have := mul_le_mul_of_nonneg_left (hΔ i) hk
    exact mul_le_mul_of_nonneg_right this (hw i)
  have hle : c * ∑ i ∈ Finset.range n, w i ≤ 2 / 1000 := by
    rw [Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum hterm) hsum
  have hcpos : 2 * (3 * 314 ^ 2 / 100 ^ 2 / 11) / (27182818286 / 10 ^ 10) * (2575 / 10000)
      ≤ c := by
    have h1 : (3 : ℝ) * 314 ^ 2 / 100 ^ 2 / 11 ≤ κ := by
      have : (314 : ℝ) / 100 < Real.pi := by norm_num at hpi ⊢; linarith
      have : ((314 : ℝ) / 100) ^ 2 ≤ Real.pi ^ 2 := by
        apply pow_le_pow_left₀ (by norm_num) this.le
      nlinarith
    rw [hc]
    have he' : Real.exp 1 ≤ 27182818286 / 10 ^ 10 := by norm_num at he ⊢; linarith
    have hpos : (0 : ℝ) < 2 * (3 * 314 ^ 2 / 100 ^ 2 / 11) := by norm_num
    have : 2 * (3 * 314 ^ 2 / 100 ^ 2 / 11) / (27182818286 / 10 ^ 10) ≤
        2 * κ / Real.exp 1 := by
      apply div_le_div₀ (by linarith) (by linarith) he0 he'
    nlinarith
  have hS : 0 ≤ ∑ i ∈ Finset.range n, w i := Finset.sum_nonneg (fun i _ => hw i)
  have hnum : (2 : ℝ) / 1000 <
      2 * (3 * 314 ^ 2 / 100 ^ 2 / 11) / (27182818286 / 10 ^ 10) * (2575 / 10000) *
        (393 / 100000) := by norm_num
  by_contra hcon
  have hcon' : 393 / 100000 ≤ ∑ i ∈ Finset.range n, w i := le_of_not_gt hcon
  nlinarith

end YangMills.OrbitLimits
