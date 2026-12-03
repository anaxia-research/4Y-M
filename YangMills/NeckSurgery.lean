import Mathlib

/-!
# Bhattacharjee's neck surgery

Appendix S of the paper, Lemma S.7, Proposition S.8 and Corollary S.9. A far linked support whose
two meeting points are separated by a unit-square neck at a free slab is cut at the neck and capped
by one plaquette on each side; the two sides are components with one meeting point each, and
`w(K) = (t²/4) w(K_L) w(K_R)`. Summing over the necks, with the bound of the paper for the components
with one meeting point, the far necks weigh below `1.86·10⁻⁵` per link.

This file proves the algebra and the constants: the weight identity, the Euler count across the
neck, the size factor `n e^(-δn) ≤ 1/(eδ)`, and the numerical bounds. The surgery itself (that the
capped sides are closed components with one meeting point each, and that the map is injective) is
proved in the paper.

Deep Bhattacharjee took the idea of cutting at a neck and capping from G. Perelman, *Ricci flow
with surgery on three-manifolds*, arXiv:math/0303109 (2003).
-/

namespace YangMills.NeckSurgery

/-- Lemma S.7(ii): with `w = t^n 2^χ` (sheet numbers `1`, the seam factors unchanged), the neck has
`2` more plaquettes and `χ` drops by `2`, so `w(K) = (t²/4) w(K_L) w(K_R)`. -/
theorem weight_ratio (t : ℝ) (nL nR : ℕ) (χL χR : ℤ) :
    t ^ (nL + nR + 2) * (2 : ℝ) ^ (χL + χR - 2) =
      t ^ 2 / 4 * (t ^ nL * (2 : ℝ) ^ χL) * (t ^ nR * (2 : ℝ) ^ χR) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [zpow_sub₀ h2, zpow_add₀ h2, pow_add, pow_add]
  have h4 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  rw [h4]
  ring

/-- The Euler count across the neck: the surface of `K` has the vertices of the two capped sides,
four more edges and two more faces, so `χ = χ_L + χ_R - 2`. -/
theorem euler_neck (V VL VR E EL ER F FL FR : ℤ) (hV : V = VL + VR) (hE : E = EL + ER + 4)
    (hF : F = FL + FR + 2) : V - E + F = (VL - EL + FL) + (VR - ER + FR) - 2 := by
  omega

/-- The size factor: `n e^(-δn) ≤ 1/(eδ)` for every `n`, from `x ≤ e^(x-1)`. -/
theorem size_factor {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (n : ℝ) * Real.exp (-(δ * n)) ≤ 1 / (Real.exp 1 * δ) := by
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hpos : 0 < Real.exp (δ * n) := Real.exp_pos _
  have key : δ * n * Real.exp 1 ≤ Real.exp (δ * n) := by
    have hx := Real.add_one_le_exp (δ * n - 1)
    rw [sub_add_cancel, Real.exp_sub, le_div_iff₀ he1] at hx
    exact hx
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos (mul_pos he1 hδ)]
  have hr : (n : ℝ) * (Real.exp 1 * δ) = δ * n * Real.exp 1 := by ring
  rw [hr, one_mul]
  exact key

/-- With `δ = d - d' = 13/2500 - 10⁻⁵`, the size factor is below `70.9`. -/
theorem size_bound : 1 / (Real.exp 1 * (13 / 2500 - 1 / 100000)) < 70.9 := by
  have he := Real.exp_one_gt_d9
  rw [div_lt_iff₀ (mul_pos (Real.exp_pos 1) (by norm_num))]
  nlinarith [he]

/-- The constant of the neck: `c₀ = t'²Ψ⁴/(4(1-s)²) < 0.0060871` at `t' = 0.15236`, `Ψ = 100/99`,
`s = 3/800`. -/
theorem c0_bound : (0.15236 : ℝ) ^ 2 * (100 / 99) ^ 4 / (4 * (1 - 3 / 800) ^ 2) < 0.0060871 := by
  norm_num

/-- The components with one meeting point of Proposition Q (the paper's raised-activity bound
without `Zᵐ`) weigh below `Φ₁ = 2.29196·10⁻³` per link. -/
theorem one_point_parts :
    (4.1960e-9 : ℝ) + 9.5903e-12 + 1.1642085e-3 + 1.1277386e-3 < 2.29196e-3 := by
  norm_num

/-- Proposition S.8: two sides at `4 · 70.9` each and the neck links at `12` give
`c₀ (567.2 + 12) Φ₁² < 1.86·10⁻⁵`. -/
theorem far_necks : (0.0060871 : ℝ) * (4 * 70.9 * 2 + 12) * (2.29196e-3) ^ 2 < 1.86e-5 := by
  norm_num

/-- Corollary S.9: the budget `3/200` holds with `3.73·10⁻³` left for the rest. -/
theorem neck_budget : (8.0017e-3 : ℝ) + 3.24748e-3 + 1.86e-5 + 3.73e-3 < 3 / 200 := by
  norm_num

end YangMills.NeckSurgery
