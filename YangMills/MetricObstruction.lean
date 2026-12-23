import Mathlib
import YangMills.StrongCoupling.StarThreshold

/-!
# The metric obstruction for the star response: the closed-form bound `β⋆/(1 - β⋆²/4)`

The elementary part of Proposition `prop:metric`: a change of bi-invariant metric on `SU(2)`
cannot lower the propagation coefficient of the seven-spin system below
`c_m = A(2|β_W|)/2 ≥ g(|β_W|)`, where `g(β) = β/(2(1 + √(1 + β²)))`, and `6γ < 1` cannot be
certified once `c_m ≥ c⋆ = (√37 - 5)/12`. The Bessel ratio `A` and the inequality `c_m ≥ g` are
proved in the paper; here they enter as a hypothesis on a function `cm`.

* `lam_cstar`: `λ(c⋆) = 6 c⋆ s(c⋆) = 1` exactly.
* `sqrt_betaC`, `g_betaC`: with `β_c = β⋆/(1 - β⋆²/4) = 4c⋆/(1 - 4c⋆²)`,
  `√(1 + β_c²) = (1 + 4c⋆²)/(1 - 4c⋆²)` and `g(β_c) = c⋆`.
* `cstar_le_g_iff`: for `β ≥ 0`, `c⋆ ≤ g(β)` if and only if `β_c ≤ β`.
* `betaC_bounds`: `0.373070 < β_c < 0.373071`.
* `metric_obstruction`: if `g(β) ≤ c_m(β) ≤ β/4` and `β_c ≤ β < 2/3`, then
  `λ(c_m(β)) ≥ 1`; so the root `β_m` of `A(2β) = 2c⋆` is at most `β_c = 0.37307…`.
* `amos_root`, `amos_sign`: `L = κ/(2 + √(κ² + 4))` solves `4a + κa² - κ = 0`, and every
  `a ≥ L` has `κ - κa² - 4a ≤ 0` (the sign of `κ²(A/κ)'` in part (i)).
-/

namespace YangMills.MetricObstruction

open YangMills.StrongCoupling.StarThreshold

/-- The lower bound `g(β) = β/(2(1 + √(1 + β²)))` of the metric coefficient `c_m = A(2β)/2`. -/
noncomputable def g (β : ℝ) : ℝ := β / (2 * (1 + Real.sqrt (1 + β ^ 2)))

/-- The closed-form threshold `β_c = β⋆/(1 - β⋆²/4)`. -/
noncomputable def betaC : ℝ := betaStar / (1 - betaStar ^ 2 / 4)

theorem cstar_pos : 0 < cstar := by
  have := sqrt37_bounds; unfold cstar; linarith

theorem cstar_lt : cstar < 1 / 6 := beta_star_bounds.2.2

/-- `λ(c⋆) = 6 c⋆ s(c⋆) = 1`: `c⋆` is the root of `1 - 10c - 12c²`. -/
theorem lam_cstar : lam cstar = 1 := by
  have h := one_sub_lam cstar cstar_pos.le cstar_lt.le
  have hq : 1 - 10 * cstar - 12 * cstar ^ 2 = 0 := by
    unfold cstar
    nlinarith [sqrt37_sq]
  rw [hq, zero_div] at h
  linarith

theorem betaStar_eq : betaStar = 4 * cstar := by unfold betaStar cstar; ring

/-- `β_c = 4c⋆/(1 - 4c⋆²)`. -/
theorem betaC_eq : betaC = 4 * cstar / (1 - 4 * cstar ^ 2) := by
  unfold betaC; rw [betaStar_eq]; ring

theorem one_sub_pos : 0 < 1 - 4 * cstar ^ 2 := by
  have := cstar_pos; have := cstar_lt; nlinarith

/-- `√(1 + β_c²) = (1 + 4c⋆²)/(1 - 4c⋆²)`. -/
theorem sqrt_betaC :
    Real.sqrt (1 + betaC ^ 2) = (1 + 4 * cstar ^ 2) / (1 - 4 * cstar ^ 2) := by
  have hp := one_sub_pos
  have h : 1 + betaC ^ 2 = ((1 + 4 * cstar ^ 2) / (1 - 4 * cstar ^ 2)) ^ 2 := by
    rw [betaC_eq]; field_simp; ring
  rw [h, Real.sqrt_sq (by positivity)]

/-- `g(β_c) = c⋆`. -/
theorem g_betaC : g betaC = cstar := by
  have hp := one_sub_pos
  unfold g
  rw [sqrt_betaC, betaC_eq]
  field_simp
  ring

/-- For `β ≥ 0`: `c⋆ ≤ g(β)` if and only if `β_c ≤ β`. Writing `R = √(1 + β²)`, the inequality
`c⋆ ≤ g(β)` is `β - 2c⋆ ≥ 2c⋆ R`, and squaring gives `β((1 - 4c⋆²)β - 4c⋆) ≥ 0`. -/
theorem cstar_le_g_iff (β : ℝ) (hβ : 0 ≤ β) : cstar ≤ g β ↔ betaC ≤ β := by
  have hc := cstar_pos
  have hc6 := cstar_lt
  have hp := one_sub_pos
  set R := Real.sqrt (1 + β ^ 2) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = 1 + β ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 0 < 2 * (1 + R) := by positivity
  have hg : cstar ≤ g β ↔ 2 * cstar * (1 + R) ≤ β := by
    unfold g; rw [← hR, le_div_iff₀ hden]; constructor <;> intro h <;> linarith
  rw [hg, betaC_eq, div_le_iff₀ hp]
  constructor
  · intro h
    have h1 : 2 * cstar * R ≤ β - 2 * cstar := by linarith
    have h2 : 0 ≤ 2 * cstar * R := by positivity
    have h3 : (2 * cstar * R) ^ 2 ≤ (β - 2 * cstar) ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : 0 ≤ β * ((1 - 4 * cstar ^ 2) * β - 4 * cstar) := by nlinarith
    rcases hβ.lt_or_eq with hb | hb
    · have := (mul_nonneg_iff_of_pos_left hb).1 h4; linarith
    · subst hb; nlinarith
  · intro h
    have hb : 4 * cstar ≤ β := by nlinarith
    have h4 : 0 ≤ β * ((1 - 4 * cstar ^ 2) * β - 4 * cstar) := by
      apply mul_nonneg hβ; linarith
    have h5 : (2 * cstar * R) ^ 2 ≤ (β - 2 * cstar) ^ 2 := by nlinarith
    have h6 : 0 ≤ β - 2 * cstar := by linarith
    have h7 : 2 * cstar * R ≤ β - 2 * cstar := by
      by_contra hh
      have hh' := not_le.1 hh
      nlinarith
    linarith

/-- `0.373070 < β_c < 0.373071`. -/
theorem betaC_bounds : 0.373070 < betaC ∧ betaC < 0.373071 := by
  obtain ⟨h1, h2, -⟩ := beta_star_bounds
  have hp : 0 < 1 - betaStar ^ 2 / 4 := by nlinarith
  unfold betaC
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

/-- The metric obstruction: if a metric coefficient satisfies `g(β) ≤ c_m ≤ β/4` (the lower bound
of part (ii) and `c_m ≤ c`), and `β_c ≤ β < 2/3`, then `6 c_m s(c_m) ≥ 1`, so the seven-spin
system in that metric cannot certify `6γ < 1`. Hence `β_m ≤ β_c = β⋆/(1 - β⋆²/4)`. -/
theorem metric_obstruction (β cm : ℝ) (hβ : betaC ≤ β) (hβ' : β < 2 / 3)
    (hlow : g β ≤ cm) (hup : cm ≤ β / 4) : 1 ≤ lam cm := by
  have hb0 : 0 ≤ β := le_trans (by linarith [betaC_bounds.1]) hβ
  have hc : cstar ≤ cm := ((cstar_le_g_iff β hb0).2 hβ).trans hlow
  have hc6 : cm ≤ 1 / 6 := by linarith
  by_contra hlt
  have := (lam_lt_one_iff cm (cstar_pos.le.trans hc) hc6).1 (not_le.1 hlt)
  linarith

/-- The Amos root: with `s = √(κ² + 4)` and `L = κ/(2 + s)`, `4L + κL² - κ = 0`, because
`4(2 + s) + κ² - (2 + s)² = 4 + κ² - s² = 0`. -/
theorem amos_root (κ : ℝ) :
    4 * (κ / (2 + Real.sqrt (κ ^ 2 + 4))) + κ * (κ / (2 + Real.sqrt (κ ^ 2 + 4))) ^ 2 - κ = 0 := by
  have hs : Real.sqrt (κ ^ 2 + 4) ^ 2 = κ ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hd : 2 + Real.sqrt (κ ^ 2 + 4) ≠ 0 := by positivity
  have hu := mul_inv_cancel₀ hd
  rw [div_eq_mul_inv]
  set s := Real.sqrt (κ ^ 2 + 4)
  set u := (2 + s)⁻¹
  linear_combination (-κ * u ^ 2) * hs + (κ * (1 + u * (s - 2))) * hu

/-- For `κ ≥ 0` the map `a ↦ 4a + κa² - κ` is nondecreasing on `a ≥ 0` and vanishes at `L`; so
`A ≥ L` (the Amos bound) gives `κ - κA² - 4A ≤ 0`, the sign of `κ²(A/κ)'`. -/
theorem amos_sign (κ a : ℝ) (hκ : 0 ≤ κ) (ha : κ / (2 + Real.sqrt (κ ^ 2 + 4)) ≤ a) :
    κ - κ * a ^ 2 - 4 * a ≤ 0 := by
  have hL0 : 0 ≤ κ / (2 + Real.sqrt (κ ^ 2 + 4)) := by positivity
  have h := amos_root κ
  set L := κ / (2 + Real.sqrt (κ ^ 2 + 4))
  nlinarith [mul_le_mul ha ha hL0 (hL0.trans ha), mul_nonneg hκ (sub_nonneg.2 ha)]

end YangMills.MetricObstruction
