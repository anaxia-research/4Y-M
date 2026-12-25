import Mathlib

/-!
# The growth rate of junction polymers, the crossover truncation and the group windows

This module formalises the exact arithmetic behind the results of version 7 that sharpen the
growth rate of the polymers with junctions, the truncated crossover bound of the appendix on
Bałaban's programme, and the edges of the time-axis gap for other groups.

* **The growth rate** (Theorems `r51a:thm:rate` and `r58b:thm:rate`). The certified rates are
  `μ₁ = 50000/8531 < 5.8610` and `μ♯ = 1000000/177187 < 5.6438` (`mu_one_lt`, `mu_sharp_lt`).
  At `β_W = 2/3`, where `5.8987 < 1/t < 5.8988`, the product `μ♯ t` lies in `(0.95676, 0.95678)`
  (`mu_sharp_t_bounds`), and the component bound `4 C♯ < 1.4772` holds for `C♯ < 0.36928`
  (`four_C_sharp_lt`).
* **The size-resolved tail** (Corollary `r58b:cor:tail`). With `y₀ = 8047/50000` and
  `y♯ = 177187/1000000`, `y₀/y♯ = 160940/177187` (`ratio_y`), its 24th power is below `0.099443`
  (`ratio_pow_24_lt`), and the gain factor `(0.36928/0.43883) · 0.099443` is below `0.0837`
  (`tail_factor_lt`).
* **The exact counts to 24 plaquettes** (Proposition `r58a:prop:enum24`): the `12014480` closed
  even polymers with `24` plaquettes through a plaquette split into `2273376` surfaces and
  `9741104` others (`counts_24`).
* **What a counting proof at `2/3` needs** (Remarks `r58a:rem:growth`, `r58b:rem:gives`). With a
  root constant `0.4621` the tail `12 C x^26` fits under `7.1 · 10⁻³` at `x = 0.774` but not at
  `x = 0.7741` (`tail_fits_at`, `tail_fails_at`), and `0.774 · 5.89876 < 4.5657` (`rate_needed`).
  With `C = 0.36928` and `t = 1/5.89876`, the sum `12 C (μt)^24 / (1 - μt)` exceeds `7.1 · 10⁻³`
  at `μ = 4.3` and stays below it at `μ = 4.25` (`sum_at_43`, `sum_at_425`).
* **The truncated crossover bound** (Theorem `bp64:thm:local`). With `u = 32/63`,
  `(3/32) u^9 < 1/4097` and `u^9/16 < 1/4097`, while `(3/32) u^8 < 1/4097` fails
  (`crossover_nine`, `crossover_nine_half`, `crossover_eight_fails`).
* **The time-axis gap for other groups** (Corollary `ycr:cor:groups`): the window `0.54515` of
  `SU(3)` gives `g₀² h^∨ = 18/0.54515 < 33.02`, and the window `0.55243` of `Sp(2)` gives
  `24/0.55243 < 43.45` (`su3_edge`, `sp2_edge`).
* **The correlation length** (Corollary `ua64:cor:torus`): `1/(1.53 · 10⁻¹⁷) < 6.54 · 10¹⁶`
  (`xi_bound`).

The site inequalities, the enumeration of the polymers and the analytic estimates are proved in the
paper; the certificates and the enumeration are in the supplementary files.
-/

namespace YangMills.Bhattacharjee.GrowthRate

/-! ### 1. The certified rates -/

/-- Theorem `r51a:thm:rate`: `μ₁ = 50000/8531 < 5.8610`. -/
theorem mu_one_lt : (50000 / 8531 : ℚ) < 5.8610 := by norm_num

/-- Theorem `r58b:thm:rate`: `μ♯ = 1000000/177187 < 5.6438`. -/
theorem mu_sharp_lt : (1000000 / 177187 : ℚ) < 5.6438 := by norm_num

/-- The certified rate `μ♯` lies below `1/t(2/3) > 5.8987`. -/
theorem mu_sharp_lt_inv_t : (1000000 / 177187 : ℚ) < 5.8987 := by norm_num

/-- Remark `r58b:rem:gives`(a): for `5.8987 < x < 5.8988` (the value of `1/t` at `β_W = 2/3`),
`μ♯ / x ∈ (0.95676, 0.95678)`. -/
theorem mu_sharp_t_bounds (x : ℚ) (h1 : 5.8987 < x) (h2 : x < 5.8988) :
    0.95676 < (1000000 / 177187 : ℚ) / x ∧ (1000000 / 177187 : ℚ) / x < 0.95678 := by
  have hx : (0 : ℚ) < x := by linarith
  constructor
  · rw [lt_div_iff₀ hx]; nlinarith
  · rw [div_lt_iff₀ hx]; nlinarith

/-- Theorem `r58b:thm:rate`(iii): `4 C♯ < 1.4772` whenever `C♯ < 0.36928`. -/
theorem four_C_sharp_lt (C : ℚ) (h : C < 0.36928) : 4 * C < 1.4772 := by linarith

/-! ### 2. The size-resolved tail -/

/-- `y₀ / y♯ = (8047/50000) / (177187/1000000) = 160940/177187`. -/
theorem ratio_y : ((8047 / 50000 : ℚ) / (177187 / 1000000)) = 160940 / 177187 := by norm_num

/-- `(160940/177187)^24 < 0.099443`. -/
theorem ratio_pow_24_lt : ((160940 / 177187 : ℚ)) ^ 24 < 0.099443 := by norm_num

/-- Corollary `r58b:cor:tail`: `(0.36928/0.43883) · 0.099443 < 0.0837`. -/
theorem tail_factor_lt : (0.36928 / 0.43883 : ℚ) * 0.099443 < 0.0837 := by norm_num

/-- The gain factor of Corollary `r58b:cor:tail` at `N = 24`, for any `C♯ ≤ 0.36928` and
`C₀ ≥ 0.43883`. -/
theorem tail_gain (Cs C0 : ℚ) (h2 : Cs ≤ 0.36928) (h3 : 0.43883 ≤ C0) :
    Cs / C0 * ((160940 / 177187 : ℚ)) ^ 24 < 0.0837 := by
  have hC0 : (0 : ℚ) < C0 := by linarith
  have hr := ratio_pow_24_lt
  have hr0 : (0 : ℚ) ≤ ((160940 / 177187 : ℚ)) ^ 24 := by positivity
  have hq : Cs / C0 ≤ 0.36928 / 0.43883 := by
    rw [div_le_div_iff₀ hC0 (by norm_num)]; nlinarith
  calc Cs / C0 * ((160940 / 177187 : ℚ)) ^ 24
      ≤ 0.36928 / 0.43883 * ((160940 / 177187 : ℚ)) ^ 24 :=
        mul_le_mul_of_nonneg_right hq hr0
    _ < 0.36928 / 0.43883 * 0.099443 := by
        apply mul_lt_mul_of_pos_left hr; norm_num
    _ < 0.0837 := tail_factor_lt

/-! ### 3. The exact counts to 24 plaquettes -/

/-- Proposition `r58a:prop:enum24`: `2273376 + 9741104 = 12014480`. -/
theorem counts_24 : 2273376 + 9741104 = 12014480 := by norm_num

/-! ### 4. What a counting proof at `2/3` needs -/

/-- Remark `r58a:rem:growth`(b): `12 · 0.4621 · 0.774^26 < 7.1 · 10⁻³`. -/
theorem tail_fits_at : (12 : ℚ) * 0.4621 * 0.774 ^ 26 < 0.0071 := by norm_num

/-- Remark `r58a:rem:growth`(b): `12 · 0.4621 · 0.7741^26 > 7.1 · 10⁻³`. -/
theorem tail_fails_at : (0.0071 : ℚ) < 12 * 0.4621 * 0.7741 ^ 26 := by norm_num

/-- Remark `r58a:rem:growth`(b): `0.774 · 5.89876 < 4.5657`. -/
theorem rate_needed : (0.774 : ℚ) * 5.89876 < 4.5657 := by norm_num

/-- Remark `r58b:rem:gives`(a): at `μ = 4.3` the size-resolved sum exceeds `7.1 · 10⁻³`. -/
theorem sum_at_43 :
    (0.0071 : ℚ) < 12 * 0.36928 * (4.3 / 5.89876) ^ 24 / (1 - 4.3 / 5.89876) := by norm_num

/-- Remark `r58b:rem:gives`(a): at `μ = 4.25` the size-resolved sum is below `7.1 · 10⁻³`. -/
theorem sum_at_425 :
    (12 : ℚ) * 0.36928 * (4.25 / 5.89876) ^ 24 / (1 - 4.25 / 5.89876) < 0.0071 := by norm_num

/-! ### 5. The truncated crossover bound -/

/-- Theorem `bp64:thm:local`: `(3/32) (32/63)^9 < 1/4097`. -/
theorem crossover_nine : (3 / 32 : ℚ) * (32 / 63) ^ 9 < 1 / 4097 := by norm_num

/-- Theorem `bp64:thm:equiv`: `(32/63)^9 / 16 < 1/4097`. -/
theorem crossover_nine_half : ((32 / 63 : ℚ)) ^ 9 / 16 < 1 / 4097 := by norm_num

/-- Eight factors are not enough: `(3/32) (32/63)^8 ≥ 1/4097`. -/
theorem crossover_eight_fails : (1 / 4097 : ℚ) ≤ (3 / 32) * (32 / 63) ^ 8 := by norm_num

/-! ### 6. The time-axis gap for other groups and the correlation length -/

/-- Corollary `ycr:cor:groups`, `SU(3)`: `18/0.54515 < 33.02`. -/
theorem su3_edge : (18 / 0.54515 : ℚ) < 33.02 := by norm_num

/-- Corollary `ycr:cor:groups`, `Sp(2)`: `24/0.55243 < 43.45`. -/
theorem sp2_edge : (24 / 0.55243 : ℚ) < 43.45 := by norm_num

/-- Corollary `ua64:cor:torus`: `1/(1.53 · 10⁻¹⁷) < 6.54 · 10¹⁶`. -/
theorem xi_bound : (1 / (1.53 * 10 ^ (-17 : ℤ)) : ℚ) < 6.54 * 10 ^ (16 : ℕ) := by norm_num

end YangMills.Bhattacharjee.GrowthRate
