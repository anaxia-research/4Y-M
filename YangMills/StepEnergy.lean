import Mathlib

/-!
# The energy of one step (Proposition `app:qhf:prop:click`)

One step of the orbit splits into a doubling at fixed coupling and a passage through the
couplings. Under the friction condition `(F_κ)`, `e_i - e_0 ≤ κ m_i`, the derivative of the
pressure along the passage is at most `(2κ/e) Σ_i e^{-T m_i}`.

* `weight_le`: `x e^{-x} ≤ (2/e) e^{-x/2}` for `x ≥ 0`.
* `mouth_bound`: the finite-sum form of the bound on `∂_u X(2T; u)`.
* `width_avg`, `width_bound`: every step of the orbit has `Δb < log 2 / 2.59123 < 0.2675`.
* `exp_sub_one_le`, `doubling_ratio`: below `2.3·10⁻⁴` the doubling `X(2T) ≤ (e^{64X(T)} - 1)²`
  does not raise the pressure.
* `factor_one_loop`, `factor_crossover`: `2κΔb/e < 0.53` at `κ = 3π²/11`, `Δb = 0.2675`, and
  `< 0.66` at `κ = 3.31`.
-/

namespace YangMills.StepEnergy

open Real

/-- `y e^{-y} ≤ e^{-1}`. -/
theorem mul_exp_neg_le (y : ℝ) : y * exp (-y) ≤ exp (-1) := by
  have h := add_one_le_exp (y - 1)
  have hy : y ≤ exp (y - 1) := by linarith
  have hpos : 0 < exp (-y) := exp_pos _
  calc y * exp (-y) ≤ exp (y - 1) * exp (-y) := mul_le_mul_of_nonneg_right hy hpos.le
    _ = exp (-1) := by rw [← exp_add]; ring_nf

/-- `x e^{-x} ≤ (2/e) e^{-x/2}`, the weight of one level. -/
theorem weight_le (x : ℝ) : x * exp (-x) ≤ 2 * exp (-1) * exp (-(x / 2)) := by
  have h := mul_exp_neg_le (x / 2)
  have hpos : 0 < exp (-(x / 2)) := exp_pos _
  have hx : x * exp (-x) = 2 * ((x / 2) * exp (-(x / 2))) * exp (-(x / 2)) := by
    rw [mul_assoc 2, mul_assoc, ← exp_add]; ring_nf
  rw [hx]
  have := mul_le_mul_of_nonneg_right h hpos.le
  nlinarith

/-- The finite-sum form of Proposition `app:qhf:prop:click`: with energies `m_i ≥ 0`, energy
shifts `g_i = e_i - e_0 ≤ κ m_i` and `T ≥ 0`,
`2T Σ e^{-2T m_i} g_i / (1 + Σ e^{-2T m_i}) ≤ (2κ/e) Σ e^{-T m_i}`. -/
theorem mouth_bound {ι : Type*} (s : Finset ι) (m g : ι → ℝ) (T κ : ℝ) (hT : 0 ≤ T)
    (hκ : 0 ≤ κ) (hg : ∀ i ∈ s, g i ≤ κ * m i) :
    2 * T * (∑ i ∈ s, exp (-(2 * T * m i)) * g i) / (1 + ∑ i ∈ s, exp (-(2 * T * m i))) ≤
      2 * κ * exp (-1) * ∑ i ∈ s, exp (-(T * m i)) := by
  set D := 1 + ∑ i ∈ s, exp (-(2 * T * m i)) with hDdef
  have hD : 1 ≤ D := by
    have : 0 ≤ ∑ i ∈ s, exp (-(2 * T * m i)) := Finset.sum_nonneg fun i _ => (exp_pos _).le
    linarith
  set R := 2 * κ * exp (-1) * ∑ i ∈ s, exp (-(T * m i)) with hRdef
  have hR : 0 ≤ R := by
    have : 0 ≤ ∑ i ∈ s, exp (-(T * m i)) := Finset.sum_nonneg fun i _ => (exp_pos _).le
    have : 0 ≤ exp (-1 : ℝ) := (exp_pos _).le
    positivity
  have hN : 2 * T * (∑ i ∈ s, exp (-(2 * T * m i)) * g i) ≤ R := by
    have h1 : 2 * T * (∑ i ∈ s, exp (-(2 * T * m i)) * g i) ≤
        ∑ i ∈ s, κ * ((2 * T * m i) * exp (-(2 * T * m i))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have he : 0 ≤ exp (-(2 * T * m i)) := (exp_pos _).le
      have := mul_le_mul_of_nonneg_left (hg i hi) he
      have h2T : 0 ≤ 2 * T := by linarith
      have := mul_le_mul_of_nonneg_left this h2T
      nlinarith
    have h2 : ∑ i ∈ s, κ * ((2 * T * m i) * exp (-(2 * T * m i))) ≤
        ∑ i ∈ s, κ * (2 * exp (-1) * exp (-(T * m i))) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hw := weight_le (2 * T * m i)
      have : 2 * T * m i / 2 = T * m i := by ring
      rw [this] at hw
      exact mul_le_mul_of_nonneg_left hw hκ
    have h3 : ∑ i ∈ s, κ * (2 * exp (-1) * exp (-(T * m i))) = R := by
      rw [hRdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The width of a step: the mean of `ℓ'` is above `2.59123`, from `π > 3.141592`. -/
theorem width_avg :
    (259123 / 100000 : ℝ) <
      ((3 * π ^ 2 / 11 - (51 / 121) / (40658 / 10000)) +
        (3 * π ^ 2 / 11 - (51 / 121) / (13 / 3))) / 2 := by
  have hpi := pi_gt_d6
  nlinarith

/-- `Δb_i ≤ log 2 / 2.59123 < 0.2675`. -/
theorem width_bound : log 2 / (259123 / 100000) < 2675 / 10000 := by
  have h := log_two_lt_d9
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-- At the one-loop rate `κ = 3π²/11` and `Δb < 0.2675` the factor `2κΔb/e` is below `0.53`. -/
theorem factor_one_loop : 2 * (3 * π ^ 2 / 11) * (2675 / 10000) / exp 1 < 53 / 100 := by
  have hpi := pi_lt_d4
  have hpi0 := pi_pos
  have he := exp_one_gt_d9
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- At `κ = 3.31` and `Δb < 0.2675` the factor is below `0.66`. -/
theorem factor_crossover : 2 * (331 / 100 : ℝ) * (2675 / 10000) / exp 1 < 66 / 100 := by
  have he := exp_one_gt_d9
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- `e^y - 1 ≤ y/(1 - y)` for `0 ≤ y < 1`. -/
theorem exp_sub_one_le (y : ℝ) (h0 : 0 ≤ y) (h1 : y < 1) : exp y - 1 ≤ y / (1 - y) := by
  have h := exp_bound_div_one_sub_of_interval h0 h1
  have hpos : 0 < 1 - y := by linarith
  have : 1 / (1 - y) - 1 = y / (1 - y) := by field_simp; ring
  linarith

/-- The doubling at fixed coupling does not raise the pressure below `2.3·10⁻⁴`:
`4096 x ≤ 0.9705 (1 - 64x)²` for `0 ≤ x ≤ 2.3·10⁻⁴`. -/
theorem doubling_ratio (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 23 / 100000) :
    4096 * x ≤ 9705 / 10000 * (1 - 64 * x) ^ 2 := by
  nlinarith

end YangMills.StepEnergy
