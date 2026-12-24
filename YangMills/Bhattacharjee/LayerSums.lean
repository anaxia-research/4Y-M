import Mathlib

/-!
# Bhattacharjee's layer sums: the decay parameter, the cube sizes and the contraction region

This module formalises the elementary real analysis and the exact arithmetic behind three results
of the paper.

* **The decay parameter** (Lemma `rb:lem:r`). For `0 < β < 2/3` put
  `D(β) = (1-β)^2 - β^2/4` and `r(β) = ((1-β) - √D(β)) / (β/2)`. Then
  `D(β) = (1 - 3β/2)(1 - β/2) > 0` (`D_factor`, `D_pos`), `r(β)` is the smaller root of
  `β/4 x^2 - (1-β) x + β/4` (`p_r`, `r_lt_of_p_neg`, `lt_r_of_p_pos`), `0 < r(β) < 3β/2`
  (`r_pos`, `r_lt_alpha`), and the normalisation of the Poisson kernel in Lemma `rb:lem:layer`,
  `(β/4)(1/r - r) = √D` (`poisson_normalisation`), holds.
* **The cube sizes** (Remark `rb:rem:table`). For the datum torus of time extent `T` the sharper
  vortex error is `ε*(T;β) = 144 β^2 T^3 (1+r) r^(T-1) / ((1 - r^(2T)) √D)` and
  `δ*(T;β) = -log(1 - 7/8 ε*(T;β))`. The theorem `cube_certificate` turns two rational bounds
  `r(β) < r₊`, `s₋ ≤ √D(β)` and one rational inequality into `ε* < 8/7` and `δ* ≤ c/2`,
  `c = 1/4160`; the theorems `cube_at_047388` … `cube_at_0666` apply it to the seven entries
  `T = 17, 18, 23, 33, 75, 126, 463` at `b = 0.47388, 0.5, 0.55, 0.6, 0.65, 0.66, 0.666`.
  In particular the cube of time extent `17` (spatial side `34`) satisfies both inequalities at the
  left end of the window, and the cube of time extent `16` does not (`cube_16_fails`, through the
  matching lower bound `epsStar_ge`).
* **The temporal-gauge contraction** (Theorem `ra:thm:contraction`, Corollary `ra:cor:region`). With
  `α = β_t/2 + 3β_s`, `α < 1` is the half-plane `β_s < (1 - β_t/2)/3` (`alpha_lt_one_iff`); on it
  `X = 2(1-3β_s)/β_t ≥ 1/α` (`contraction_X_ge`), so `log(X + √(X^2-1)) ≥ log(1/α)`
  (`contraction_log_ge`); and the areas of the region `R` and of the part `R'` left by the contraction
  are the exact rationals of the corollary, so the contraction removes between `41.2%` and `41.3%`
  of `R` (`area_R`, `area_R'`, `removed_fraction`).

The influence-matrix estimates, the walk expansion of the layer sums and the vortex bound itself are
proved in the paper and are not formalised here.
-/

namespace YangMills.Bhattacharjee.LayerSums

open Real

/-! ### 1. The decay parameter -/

/-- `D(β) = (1-β)^2 - β^2/4`. -/
noncomputable def D (β : ℝ) : ℝ := (1 - β) ^ 2 - β ^ 2 / 4

/-- The decay parameter `r(β) = ((1-β) - √D(β)) / (β/2)`. -/
noncomputable def r (β : ℝ) : ℝ := ((1 - β) - √(D β)) / (β / 2)

/-- The quadratic `β/4 x^2 - (1-β) x + β/4`, whose smaller root is `r(β)`. -/
noncomputable def p (β x : ℝ) : ℝ := β / 4 * x ^ 2 - (1 - β) * x + β / 4

theorem D_factor (β : ℝ) : D β = (1 - 3 / 2 * β) * (1 - 1 / 2 * β) := by
  unfold D; ring

theorem D_pos {β : ℝ} (_h0 : 0 ≤ β) (h1 : β < 2 / 3) : 0 < D β := by
  rw [D_factor]; exact mul_pos (by linarith) (by linarith)

theorem sqrt_D_lt {β : ℝ} (h0 : 0 < β) (h1 : β < 2 / 3) : √(D β) < 1 - β := by
  have hD : D β < (1 - β) ^ 2 := by unfold D; nlinarith
  calc √(D β) < √((1 - β) ^ 2) := Real.sqrt_lt_sqrt (D_pos h0.le h1).le hD
    _ = 1 - β := Real.sqrt_sq (by linarith)

theorem r_pos {β : ℝ} (h0 : 0 < β) (h1 : β < 2 / 3) : 0 < r β := by
  unfold r; exact div_pos (by linarith [sqrt_D_lt h0 h1]) (by linarith)

/-- `r(β)` is a root of `β/4 x^2 - (1-β) x + β/4`. -/
theorem p_r {β : ℝ} (h0 : 0 < β) (h1 : β < 2 / 3) : p β (r β) = 0 := by
  have hs : √(D β) ^ 2 = D β := Real.sq_sqrt (D_pos h0.le h1).le
  have hb : β ≠ 0 := h0.ne'
  have hq : r β * (β / 2) = 1 - β - √(D β) := div_mul_cancel₀ _ (half_pos h0).ne'
  have hD : D β = (1 - β) ^ 2 - β ^ 2 / 4 := rfl
  have key : β * p β (r β) = 0 := by
    unfold p
    linear_combination (r β * (β / 2) + (1 - β - √(D β)) - 2 * (1 - β)) * hq + hs + hD
  exact (mul_eq_zero.1 key).resolve_left hb

/-- If `p(β, x) < 0` then `r(β) < x`. -/
theorem r_lt_of_p_neg {β x : ℝ} (h0 : 0 < β) (h1 : β < 2 / 3) (hx : p β x < 0) : r β < x := by
  have hD := D_pos h0.le h1
  unfold r
  rw [div_lt_iff₀ (by linarith : (0 : ℝ) < β / 2)]
  by_cases hL : 1 - β - x * (β / 2) < 0
  · linarith [Real.sqrt_nonneg (D β)]
  · replace hL := not_lt.1 hL
    have key : (1 - β - x * (β / 2)) ^ 2 < D β := by
      unfold p at hx; unfold D; nlinarith [mul_neg_of_pos_of_neg h0 hx]
    have h2 := Real.sqrt_lt_sqrt (sq_nonneg _) key
    rw [Real.sqrt_sq hL] at h2
    linarith

/-- If `x (β/2) ≤ 1 - β` and `p(β, x) > 0` then `x < r(β)`. -/
theorem lt_r_of_p_pos {β x : ℝ} (h0 : 0 < β) (h1 : β < 2 / 3) (hv : x * (β / 2) ≤ 1 - β)
    (hx : 0 < p β x) : x < r β := by
  have hD := D_pos h0.le h1
  unfold r
  rw [lt_div_iff₀ (by linarith : (0 : ℝ) < β / 2)]
  have hL : 0 ≤ 1 - β - x * (β / 2) := by linarith
  have key : D β < (1 - β - x * (β / 2)) ^ 2 := by
    unfold p at hx; unfold D; nlinarith [mul_pos h0 hx]
  have h2 := Real.sqrt_lt_sqrt hD.le key
  rw [Real.sqrt_sq hL] at h2
  linarith

/-- Lemma `rb:lem:r`: `r(β) < 3β/2` on `(0, 2/3)`. -/
theorem r_lt_alpha {β : ℝ} (h0 : 0 < β) (h1 : β < 2 / 3) : r β < 3 / 2 * β := by
  apply r_lt_of_p_neg h0 h1
  have he : p β (3 / 2 * β) = β * (9 / 16 * (β - 2 / 3) * (β + 10 / 3)) := by unfold p; ring
  rw [he]
  apply mul_neg_of_pos_of_neg h0
  have ha : 0 < β + 10 / 3 := by linarith
  have hb : β - 2 / 3 < 0 := by linarith
  nlinarith

/-- Lemma `rb:lem:r`: `0 < r(β) < 3β/2 < 1` on `(0, 2/3)`. -/
theorem r_bounds {β : ℝ} (h0 : 0 < β) (h1 : β < 2 / 3) :
    0 < r β ∧ r β < 3 / 2 * β ∧ 3 / 2 * β < 1 :=
  ⟨r_pos h0 h1, r_lt_alpha h0 h1, by linarith⟩

/-- The normalisation of the Poisson kernel in Lemma `rb:lem:layer`: `(β/4)(1 - r^2) = √D r`. -/
theorem poisson_mul {β : ℝ} (h0 : 0 < β) (h1 : β < 2 / 3) :
    β / 4 * (1 - r β ^ 2) = √(D β) * r β := by
  have hs : √(D β) ^ 2 = D β := Real.sq_sqrt (D_pos h0.le h1).le
  have hb : β ≠ 0 := h0.ne'
  have hq : r β * (β / 2) = 1 - β - √(D β) := div_mul_cancel₀ _ (half_pos h0).ne'
  have hD : D β = (1 - β) ^ 2 - β ^ 2 / 4 := rfl
  have key : β * (β / 4 * (1 - r β ^ 2)) = β * (√(D β) * r β) := by
    linear_combination (-(r β * (β / 2) + (1 - β - √(D β)) + 2 * √(D β))) * hq + hs + hD
  exact mul_left_cancel₀ hb key

/-- Lemma `rb:lem:layer`: `(β/4)(1/r - r) = √D(β)`. -/
theorem poisson_normalisation {β : ℝ} (h0 : 0 < β) (h1 : β < 2 / 3) :
    β / 4 * (1 / r β - r β) = √(D β) := by
  have hq : r β ≠ 0 := (r_pos h0 h1).ne'
  have h := poisson_mul h0 h1
  apply mul_right_cancel₀ hq
  rw [← h, mul_assoc, sub_mul, one_div_mul_cancel hq]
  ring

/-- Corollary `rb:cor:replace`(a): the final factor `√(3/2) α/(1+α)` is below `1`. -/
theorem replace_ratio {β : ℝ} (h0 : 0 < β) (h1 : β < 2 / 3) :
    √(3 / 2) * (3 / 2 * β / (1 + 3 / 2 * β)) < 1 := by
  have hs : √(3 / 2) < 5 / 4 := by
    calc √(3 / 2) < √((5 / 4) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 5 / 4 := Real.sqrt_sq (by norm_num)
  have hq : 3 / 2 * β / (1 + 3 / 2 * β) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hq0 : 0 ≤ 3 / 2 * β / (1 + 3 / 2 * β) := div_nonneg (by linarith) (by linarith)
  calc √(3 / 2) * (3 / 2 * β / (1 + 3 / 2 * β)) ≤ 5 / 4 * (1 / 2) := by
        apply mul_le_mul hs.le hq hq0 (by norm_num)
    _ < 1 := by norm_num

/-! ### 2. The cube sizes -/

/-- The sharper vortex error on the datum torus of time extent `T` (equation `rb:eq:datum`). -/
noncomputable def epsStar (T : ℕ) (β : ℝ) : ℝ :=
  144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + r β) * r β ^ (T - 1) / ((1 - r β ^ (2 * T)) * √(D β))

/-- `δ*(T;β) = -log(1 - 7/8 ε*(T;β))`. -/
noncomputable def deltaStar (T : ℕ) (β : ℝ) : ℝ := -Real.log (1 - 7 / 8 * epsStar T β)

/-- `-log(1 - y) ≤ x` whenever `y ≤ x/(1+x)`, `x > 0`. -/
theorem neg_log_le {x y : ℝ} (hx : 0 < x) (hy : y ≤ x / (1 + x)) : -Real.log (1 - y) ≤ x := by
  have hy' : y * (1 + x) ≤ x := by rwa [le_div_iff₀ (by linarith)] at hy
  have hlt : x / (1 + x) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1 : 0 < 1 - y := by linarith
  have h2 : (1 - y)⁻¹ ≤ 1 + x := by
    rw [← one_div, div_le_iff₀ h1]; nlinarith
  rw [← Real.log_inv]
  have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 h1)
  linarith

/-- An upper bound for `ε*`: rational bounds `r(β) < r₊` and `s₋ ≤ √D(β)`. -/
theorem epsStar_le {β ru sl : ℝ} (T : ℕ) (h0 : 0 < β) (h1 : β < 2 / 3)
    (hp : p β ru < 0) (hru : ru < 1) (hsl : 0 < sl) (hsl2 : sl ^ 2 ≤ D β) (hT : 1 ≤ T) :
    epsStar T β ≤
      144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + ru) * ru ^ (T - 1) / ((1 - ru ^ (2 * T)) * sl) := by
  have hr0 := r_pos h0 h1
  have hrl : r β < ru := r_lt_of_p_neg h0 h1 hp
  have hsq : sl ≤ √(D β) := by
    calc sl = √(sl ^ 2) := (Real.sqrt_sq hsl.le).symm
      _ ≤ √(D β) := Real.sqrt_le_sqrt hsl2
  have hpow : r β ^ (2 * T) ≤ ru ^ (2 * T) := by gcongr
  have hpow' : r β ^ (T - 1) ≤ ru ^ (T - 1) := by gcongr
  have hru2 : ru ^ (2 * T) < 1 := pow_lt_one₀ (by linarith) hru (by omega)
  have hden : 0 < (1 - ru ^ (2 * T)) * sl := mul_pos (by linarith) hsl
  have hden' : (1 - ru ^ (2 * T)) * sl ≤ (1 - r β ^ (2 * T)) * √(D β) :=
    mul_le_mul (by linarith) hsq hsl.le (by linarith)
  have hnn : 0 ≤ 144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + ru) * ru ^ (T - 1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (pow_nonneg (by linarith) _)
  have hnum' : 144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + r β) * r β ^ (T - 1) ≤
      144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + ru) * ru ^ (T - 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hpow'
      (pow_nonneg hr0.le _) (mul_nonneg (by positivity) (by linarith))
  unfold epsStar
  exact div_le_div₀ hnn hnum' hden hden'

/-- Remark `rb:rem:table`: a certificate for one entry. Rational bounds `r(β) < r₊` (through
`p(β, r₊) < 0`) and `s₋ ≤ √D(β)` (through `s₋^2 ≤ D(β)`), with one rational inequality, give
`ε*(T;β) < 8/7` and `δ*(T;β) ≤ c/2` for `c = 1/4160`. -/
theorem cube_certificate {β ru sl : ℝ} (T : ℕ) (h0 : 0 < β) (h1 : β < 2 / 3)
    (hp : p β ru < 0) (hru : ru < 1) (hsl : 0 < sl) (hsl2 : sl ^ 2 ≤ D β) (hT : 1 ≤ T)
    (hnum : 7 / 8 * (144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + ru) * ru ^ (T - 1) /
      ((1 - ru ^ (2 * T)) * sl)) ≤ 1 / 8320 / (1 + 1 / 8320)) :
    epsStar T β < 8 / 7 ∧ deltaStar T β ≤ 1 / 4160 / 2 := by
  have hle := epsStar_le T h0 h1 hp hru hsl hsl2 hT
  constructor
  · linarith
  · unfold deltaStar
    exact neg_log_le (by norm_num) (by linarith)

/-- `b = 0.47388`, the left end of the window: the cube of time extent `17` (spatial side `34`). -/
theorem cube_at_047388 :
    epsStar 17 (47388 / 100000) < 8 / 7 ∧ deltaStar 17 (47388 / 100000) ≤ 1 / 4160 / 2 :=
  cube_certificate (ru := 594809 / 2500000) (sl := 4697463 / 10000000) 17
    (by norm_num) (by norm_num) (by unfold p; norm_num) (by norm_num) (by norm_num)
    (by unfold D; norm_num) (by norm_num) (by norm_num)

/-- `b = 0.5`: time extent `18`. -/
theorem cube_at_05 :
    epsStar 18 (1 / 2) < 8 / 7 ∧ deltaStar 18 (1 / 2) ≤ 1 / 4160 / 2 :=
  cube_certificate (ru := 2679493 / 10000000) (sl := 2165063 / 5000000) 18
    (by norm_num) (by norm_num) (by unfold p; norm_num) (by norm_num) (by norm_num)
    (by unfold D; norm_num) (by norm_num) (by norm_num)

/-- `b = 0.55`: time extent `23`. -/
theorem cube_at_055 :
    epsStar 23 (55 / 100) < 8 / 7 ∧ deltaStar 23 (55 / 100) ≤ 1 / 4160 / 2 :=
  cube_certificate (ru := 1705543 / 5000000) (sl := 71239 / 200000) 23
    (by norm_num) (by norm_num) (by unfold p; norm_num) (by norm_num) (by norm_num)
    (by unfold D; norm_num) (by norm_num) (by norm_num)

/-- `b = 0.6`: time extent `33`. -/
theorem cube_at_06 :
    epsStar 33 (6 / 10) < 8 / 7 ∧ deltaStar 33 (6 / 10) ≤ 1 / 4160 / 2 :=
  cube_certificate (ru := 1128541 / 2500000) (sl := 10583 / 40000) 33
    (by norm_num) (by norm_num) (by unfold p; norm_num) (by norm_num) (by norm_num)
    (by unfold D; norm_num) (by norm_num) (by norm_num)

/-- `b = 0.65`: time extent `75`. -/
theorem cube_at_065 :
    epsStar 75 (65 / 100) < 8 / 7 ∧ deltaStar 75 (65 / 100) ≤ 1 / 4160 / 2 :=
  cube_certificate (ru := 211631 / 312500) (sl := 1299037 / 10000000) 75
    (by norm_num) (by norm_num) (by unfold p; norm_num) (by norm_num) (by norm_num)
    (by unfold D; norm_num) (by norm_num) (by norm_num)

/-- `b = 0.66`: time extent `126`. -/
theorem cube_at_066 :
    epsStar 126 (66 / 100) < 8 / 7 ∧ deltaStar 126 (66 / 100) ≤ 1 / 4160 / 2 :=
  cube_certificate (ru := 3911311 / 5000000) (sl := 409267 / 5000000) 126
    (by norm_num) (by norm_num) (by unfold p; norm_num) (by norm_num) (by norm_num)
    (by unfold D; norm_num) (by norm_num) (by norm_num)

set_option exponentiation.threshold 1000 in
/-- `b = 0.666`: time extent `463`. -/
theorem cube_at_0666 :
    epsStar 463 (666 / 1000) < 8 / 7 ∧ deltaStar 463 (666 / 1000) ≤ 1 / 4160 / 2 :=
  cube_certificate (ru := 4627233 / 5000000) (sl := 129131 / 5000000) 463
    (by norm_num) (by norm_num) (by unfold p; norm_num) (by norm_num) (by norm_num)
    (by unfold D; norm_num) (by norm_num) (by norm_num)

/-- A lower bound for `ε*`: rational bounds `r₋ < r(β)` and `√D(β) ≤ s₊`. -/
theorem epsStar_ge {β rl su : ℝ} (T : ℕ) (h0 : 0 < β) (h1 : β < 2 / 3) (hrl0 : 0 ≤ rl)
    (hv : rl * (β / 2) ≤ 1 - β) (hp : 0 < p β rl) (hsu : 0 ≤ su) (hsu2 : D β ≤ su ^ 2)
    (hT : 1 ≤ T) :
    144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + rl) * rl ^ (T - 1) / su ≤ epsStar T β := by
  have hr0 := r_pos h0 h1
  have hlt : rl < r β := lt_r_of_p_pos h0 h1 hv hp
  have hD := D_pos h0.le h1
  have hs0 : 0 < √(D β) := Real.sqrt_pos.2 hD
  have hsq : √(D β) ≤ su := by
    calc √(D β) ≤ √(su ^ 2) := Real.sqrt_le_sqrt hsu2
      _ = su := Real.sqrt_sq hsu
  have hr1 : r β < 1 := by linarith [r_lt_alpha h0 h1]
  have hpow : rl ^ (T - 1) ≤ r β ^ (T - 1) := by gcongr
  have hnn : 0 ≤ 144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + r β) * r β ^ (T - 1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (pow_nonneg hr0.le _)
  have hnum : 144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + rl) * rl ^ (T - 1) ≤
      144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + r β) * r β ^ (T - 1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hpow
      (pow_nonneg hrl0 _) (mul_nonneg (by positivity) (by linarith))
  have hq0 : 0 ≤ r β ^ (2 * T) := pow_nonneg hr0.le _
  have hq1 : r β ^ (2 * T) ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hden : (1 - r β ^ (2 * T)) * √(D β) ≤ su := by
    calc (1 - r β ^ (2 * T)) * √(D β) ≤ 1 * √(D β) :=
          mul_le_mul_of_nonneg_right (by linarith) hs0.le
      _ ≤ su := by linarith
  have hq : r β ^ (2 * T) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
  have hden0 : 0 < (1 - r β ^ (2 * T)) * √(D β) := mul_pos (by linarith) hs0
  unfold epsStar
  calc 144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + rl) * rl ^ (T - 1) / su
      ≤ 144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + r β) * r β ^ (T - 1) / su :=
        div_le_div_of_nonneg_right hnum hsu
    _ ≤ 144 * β ^ 2 * (T : ℝ) ^ 3 * (1 + r β) * r β ^ (T - 1) /
          ((1 - r β ^ (2 * T)) * √(D β)) :=
        div_le_div_of_nonneg_left hnn hden0 hden

/-- `y ≤ -log(1 - y)` for `y < 1`. -/
theorem le_neg_log {y : ℝ} (hy : y < 1) : y ≤ -Real.log (1 - y) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 - y by linarith)
  linarith

/-- Remark `rb:rem:table`: at the left end `b = 0.47388` the cube of time extent `16` does not
satisfy `δ* ≤ c/2`, so `17` is the least time extent that works there among `T ≥ 16`. -/
theorem cube_16_fails : 1 / 4160 / 2 < deltaStar 16 (47388 / 100000) := by
  have hge := epsStar_ge (rl := 2379234 / 10000000) (su := 4697465 / 10000000) 16
    (β := 47388 / 100000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold p; norm_num) (by norm_num) (by unfold D; norm_num) (by norm_num)
  have hle : epsStar 16 (47388 / 100000) ≤
      144 * (47388 / 100000) ^ 2 * ((16 : ℕ) : ℝ) ^ 3 * (1 + 594809 / 2500000) *
        (594809 / 2500000) ^ (16 - 1) /
        ((1 - (594809 / 2500000) ^ (2 * 16)) * (4697463 / 10000000)) :=
    epsStar_le 16 (by norm_num) (by norm_num) (by unfold p; norm_num) (by norm_num)
      (by norm_num) (by unfold D; norm_num) (by norm_num)
  unfold deltaStar
  have h1 : 7 / 8 * epsStar 16 (47388 / 100000) < 1 := by
    have : (144 * (47388 / 100000) ^ 2 * ((16 : ℕ) : ℝ) ^ 3 * (1 + 594809 / 2500000) *
        (594809 / 2500000) ^ (16 - 1) /
        ((1 - (594809 / 2500000) ^ (2 * 16)) * (4697463 / 10000000)) : ℝ) < 1 := by norm_num
    linarith
  have h2 := le_neg_log h1
  have h3 : (1 / 4160 / 2 : ℝ) < 7 / 8 * (144 * (47388 / 100000) ^ 2 * ((16 : ℕ) : ℝ) ^ 3 *
      (1 + 2379234 / 10000000) * (2379234 / 10000000) ^ (16 - 1) / (4697465 / 10000000)) := by
    norm_num
  linarith

/-! ### 3. The temporal-gauge contraction -/

/-- The contraction constant `α = β_t/2 + 3β_s`. -/
noncomputable def alpha (bs bt : ℝ) : ℝ := bt / 2 + 3 * bs

/-- `α < 1` is the half-plane below the line `β_s = (1 - β_t/2)/3`. -/
theorem alpha_lt_one_iff (bs bt : ℝ) : alpha bs bt < 1 ↔ bs < (1 - bt / 2) / 3 := by
  unfold alpha; constructor <;> intro h <;> linarith

/-- Theorem `ra:thm:contraction`: `X = 2(1-3β_s)/β_t ≥ 1/α` when `α ≤ 1`. -/
theorem contraction_X_ge {bs bt : ℝ} (hbt : 0 < bt) (hbs : 0 ≤ bs) (ha : alpha bs bt ≤ 1) :
    1 / alpha bs bt ≤ 2 * (1 - 3 * bs) / bt := by
  have ha0 : 0 < alpha bs bt := by unfold alpha; linarith
  rw [div_le_div_iff₀ ha0 hbt]
  unfold alpha at ha ⊢
  nlinarith

/-- Theorem `ra:thm:contraction`: the gap `log(X + √(X^2-1))` is at least `log(1/α)`. -/
theorem contraction_log_ge {bs bt : ℝ} (hbt : 0 < bt) (hbs : 0 ≤ bs) (ha : alpha bs bt ≤ 1) :
    Real.log (1 / alpha bs bt) ≤
      Real.log (2 * (1 - 3 * bs) / bt + √((2 * (1 - 3 * bs) / bt) ^ 2 - 1)) := by
  have ha0 : 0 < alpha bs bt := by unfold alpha; linarith
  have hX := contraction_X_ge hbt hbs ha
  apply Real.log_le_log (by positivity)
  linarith [Real.sqrt_nonneg ((2 * (1 - 3 * bs) / bt) ^ 2 - 1)]

/-- Corollary `ra:cor:region`: the area of `R = {0.47387 < β_t < 2/3, 0.0051 < β_s ≤ β_t}`. -/
theorem area_R :
    ∫ t in (47387 / 100000 : ℝ)..(2 / 3), (t - 51 / 10000) = 19613262739 / 180000000000 := by
  rw [intervalIntegral.integral_sub
    ((show Continuous fun t : ℝ => t from continuous_id).intervalIntegrable _ _)
    ((show Continuous fun _ : ℝ => (51 / 10000 : ℝ) from continuous_const).intervalIntegrable _ _)]
  simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Corollary `ra:cor:region`: the area of
`R' = {0.47387 < β_t < 2/3, (1 - β_t/2)/3 ≤ β_s ≤ β_t}`. -/
theorem area_R' :
    ∫ t in (47387 / 100000 : ℝ)..(2 / 3), (7 / 6 * t - 1 / 3) =
      69124950553 / 1080000000000 := by
  rw [intervalIntegral.integral_sub
    ((show Continuous fun t : ℝ => 7 / 6 * t from continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((show Continuous fun _ : ℝ => (1 / 3 : ℝ) from continuous_const).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  norm_num

/-- The integrand of `area_R'` is the height `β_t - (1 - β_t/2)/3` of `R'`. -/
theorem height_R' (t : ℝ) : t - (1 - t / 2) / 3 = 7 / 6 * t - 1 / 3 := by ring

/-- Corollary `ra:cor:region`: the contraction removes between `41.2%` and `41.3%` of `R`. -/
theorem removed_fraction :
    412 / 1000 < (19613262739 / 180000000000 - 69124950553 / 1080000000000 : ℝ) /
      (19613262739 / 180000000000) ∧
    (19613262739 / 180000000000 - 69124950553 / 1080000000000 : ℝ) /
      (19613262739 / 180000000000) < 413 / 1000 := by
  norm_num

end YangMills.Bhattacharjee.LayerSums
