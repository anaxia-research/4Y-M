import Mathlib

/-!
# Bhattacharjee's neck surgery

Appendix S of the paper, Lemmas S.7, S.10 and S.11, Propositions S.8 and S.12, Corollaries S.9 and S.13. A far linked support whose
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

/-- Lemma S.10: a thin cap `D` (one plaquette, or two with one common edge) has a boundary loop of
`|S| = 2|D| + 2` links and `|D| - 1` interior links, so the neck adds `|S| - 2(|D| - 1) = 4` links. -/
theorem thin_cap_links (S D : ℤ) (hS : S = 2 * D + 2) : S - 2 * (D - 1) = 4 := by
  omega

/-- Lemma S.11: two tubes cut at once give `w(K) ≤ (t²/4)² ∏ w(P)`; the identity behind it. -/
theorem weight_ratio_two (t : ℝ) (nL nR : ℕ) (χL χR : ℤ) :
    t ^ (nL + nR + 4) * (2 : ℝ) ^ (χL + χR - 4) =
      (t ^ 2 / 4) ^ 2 * (t ^ nL * (2 : ℝ) ^ χL) * (t ^ nR * (2 : ℝ) ^ χR) := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [zpow_sub₀ h2, zpow_add₀ h2, pow_add, pow_add]
  have h16 : (2 : ℝ) ^ (4 : ℤ) = 16 := by norm_num
  rw [h16]
  ring

/-- The Euler count across a double neck: same vertices, eight more edges, four more faces. -/
theorem euler_two_tubes (V VL VR E EL ER F FL FR : ℤ) (hV : V = VL + VR) (hE : E = EL + ER + 8)
    (hF : F = FL + FR + 4) : V - E + F = (VL - EL + FL) + (VR - ER + FR) - 4 := by
  omega

/-- The squared size factor: `n² e^(-δn) ≤ (2/(eδ))²`. -/
theorem size_factor_sq {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (n : ℝ) ^ 2 * Real.exp (-(δ * n)) ≤ (2 / (Real.exp 1 * δ)) ^ 2 := by
  have h := size_factor (half_pos hδ) n
  have hnn : 0 ≤ (n : ℝ) * Real.exp (-(δ / 2 * n)) := by positivity
  have hsq := mul_le_mul h h hnn (le_trans hnn h)
  have he : (n : ℝ) ^ 2 * Real.exp (-(δ * n)) =
      ((n : ℝ) * Real.exp (-(δ / 2 * n))) * ((n : ℝ) * Real.exp (-(δ / 2 * n))) := by
    have hx : -(δ * (n : ℝ)) = -(δ / 2 * n) + -(δ / 2 * n) := by ring
    rw [hx, Real.exp_add]
    ring
  have h2 : 1 / (Real.exp 1 * (δ / 2)) = 2 / (Real.exp 1 * δ) := by
    have he1 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have hd : δ ≠ 0 := hδ.ne'
    field_simp
    try ring
  rw [he, pow_two, ← h2]
  exact hsq

/-- With `δ = 13/2500 - 10⁻⁵`, the squared size factor is below `20108`. -/
theorem size_sq_bound : (2 / (Real.exp 1 * (13 / 2500 - 1 / 100000))) ^ 2 < 20108 := by
  have h := size_bound
  have hpos : 0 < 1 / (Real.exp 1 * (13 / 2500 - 1 / 100000)) :=
    div_pos one_pos (mul_pos (Real.exp_pos 1) (by norm_num))
  have e2 : 2 / (Real.exp 1 * (13 / 2500 - 1 / 100000)) =
      2 * (1 / (Real.exp 1 * (13 / 2500 - 1 / 100000))) := by ring
  rw [e2]
  nlinarith

/-- Proposition S.12(a): `13` thin caps through a plaquette and `120` through a vertex give
`c₀ (2·4·13·70.9 + 120) Φ₁² < 2.40·10⁻⁴`. -/
theorem thin_necks : (0.0060871 : ℝ) * (2 * 4 * 13 * 70.9 + 120) * (2.29196e-3) ^ 2 < 2.40e-4 := by
  norm_num

/-- Proposition S.12(b): with `T₁ = c₀²·4·20108·Φ₁²`, `T₂ = c₀²·12·70.9·Φ₁²`,
`T₃ = c₀²·4·70.9²·Φ₁²Φ₀` and `Φ₀ = 6.8978198·10⁻³`, the double necks give
`2T₁ + T₂ + 2(2T₃ + T₁Φ₀ + 2T₂Φ₀) < 3.2·10⁻⁵`. -/
theorem double_necks :
    let c := (0.0060871 : ℝ) ^ 2
    let f := (2.29196e-3 : ℝ) ^ 2
    let p := (6.8978198e-3 : ℝ)
    2 * (c * 4 * 20108 * f) + c * 12 * 70.9 * f +
      2 * (2 * (c * 4 * 70.9 ^ 2 * f * p) + c * 4 * 20108 * f * p + 2 * (c * 12 * 70.9 * f * p)) <
      3.2e-5 := by
  norm_num

/-- Corollary S.13: the budget `3/200` holds with `3.47·10⁻³` left for the rest. -/
theorem thin_budget : (8.0017e-3 : ℝ) + 3.24748e-3 + 2.40e-4 + 3.2e-5 + 3.47e-3 < 3 / 200 := by
  norm_num

end YangMills.NeckSurgery
