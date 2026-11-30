import Mathlib
import YangMills.Gluing

/-!
# The bottom of the fat window (Proposition `app:surg:prop:bottom`)

Bhattacharjee's gluing of pieces (Section `app:surg:sec:glue`) leaves the fat self-touching
surfaces with at most `120` plaquettes. Their bottom, up to `24` plaquettes, is counted
surface by surface from a seam. This module checks the exact arithmetic of the section.

* `classes_18`, …, `classes_24`, `surfaces_total` : the number of translation classes is
  `4 Σ 1/σ` over the surfaces with a given seam (Lemma `app:surg:lem:seamroot`).
* `bottom_sum` : the four sizes `18, 20, 22, 24` together weigh below `5.07·10⁻¹¹` per link.
* `seam_weight_le` (Proposition `app:surg:prop:thin`(i)) : `(5/3)^s 2^χ ≤ 4 r₀^n`.
* `weighted_window`, `unweighted_window` : with the bottom counted exactly, the rates `4.88`
  (seam weights kept) and `4.09` (seam weights bounded by `r₀^n`) on `26 ≤ n ≤ 120` fit the
  budget `6.87·10⁻³` of Theorem `app:surg:thm:glue`.
* `window_weighted`, `window_unweighted` : the implications of
  Proposition `app:surg:prop:bottom`(ii).
-/

namespace YangMills.FatWindow

open YangMills.SurfaceGrowth YangMills.Surgery YangMills.Gluing

/-- The rate with the seam weights kept, `μ = 4.88`. -/
def muW : ℚ := 488 / 100
/-- The rate with the seam weights bounded by `r₀^n`, `μ = 4.09`. -/
def muU : ℚ := 409 / 100
/-- The weight of the bottom, `5.07·10⁻¹¹`. -/
def bottom : ℚ := 507 / 10 ^ 13
/-- The budget of the fat surfaces in Theorem `app:surg:thm:glue`. -/
def fatBudget : ℚ := 687 / 100000

/-- The window `26 ≤ n ≤ 120`, `n` even: `n = 26 + 2i` for `i < 48`. -/
def window : List ℕ := List.range 48

/-- The bound `12 μ^(n-1) b^n` summed over the window. -/
def windowSum (μ b : ℚ) : ℚ := (window.map fun i => 12 * μ ^ (25 + 2 * i) * b ^ (26 + 2 * i)).sum

theorem window_last : 26 + 2 * 47 = 120 := by norm_num

/-- Translation classes (Lemma `app:surg:lem:seamroot`): `4 Σ 1/σ`; at `n = 18` all `48`
surfaces with the seam `ℓ₀` have one seam. -/
theorem classes_18 : (4 : ℚ) * 48 = 192 := by norm_num

/-- At `n = 20`: `288` surfaces with one seam and `48` with two. -/
theorem classes_20 : (4 : ℚ) * (288 + 48 / 2) = 1248 := by norm_num

/-- At `n = 22`: `2712` with one seam and `384` with two. -/
theorem classes_22 : (4 : ℚ) * (2712 + 384 / 2) = 11616 := by norm_num

/-- At `n = 24`: `15828` with one seam and `2256` with two. -/
theorem classes_24 : (4 : ℚ) * (15828 + 2256 / 2) = 67824 := by norm_num

/-- The self-touching surfaces with the seam `ℓ₀` and at most `24` plaquettes. -/
theorem surfaces_total : 48 + 336 + (2712 + 384) + (15828 + 2256) = 21564 := by norm_num

/-- Proposition `app:surg:prop:bottom`(i): the sizes `18, 20, 22, 24`. -/
theorem bottom_sum :
    (4073 / 10 ^ 14 + 7688 / 10 ^ 15 + 1917 / 10 ^ 15 + 309 / 10 ^ 15 : ℚ) < bottom := by
  unfold bottom; norm_num

/-- Proposition `app:surg:prop:thin`(i)–(ii): `(5/3)^s 2^χ ≤ 4 r₀^n` when `3s ≤ n`, `χ ≤ 2`. -/
theorem seam_weight_le (s n χ : ℕ) (hs : 3 * s ≤ n) (hχ : χ ≤ 2) :
    ((5 : ℚ) / 3) ^ s * 2 ^ χ ≤ 4 * r0 ^ n := by
  have h1 := nonsimple_le s n hs
  have h2 : (2 : ℚ) ^ χ ≤ 4 := by
    calc (2 : ℚ) ^ χ ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hχ
      _ = 4 := by norm_num
  have h3 : (0 : ℚ) ≤ ((5 : ℚ) / 3) ^ s := by positivity
  have h4 : (0 : ℚ) ≤ r0 ^ n := by unfold r0; positivity
  calc ((5 : ℚ) / 3) ^ s * 2 ^ χ ≤ r0 ^ n * 4 := mul_le_mul h1 h2 (by positivity) h4
    _ = 4 * r0 ^ n := by ring

/-- With the seam weights kept, the rate `4.88` on the window fits the budget. -/
theorem weighted_window : bottom + windowSum muW x1 < 6807 / 1000000 := by
  decide +kernel

/-- With the seam weights bounded by `r₀^n`, the rate `4.09` on the window fits the budget. -/
theorem unweighted_window : bottom + windowSum muU (r0 * x1) < 6778 / 1000000 := by
  decide +kernel

theorem weighted_fits : bottom + windowSum muW x1 ≤ fatBudget := by
  have := weighted_window; unfold fatBudget; linarith

theorem unweighted_fits : bottom + windowSum muU (r0 * x1) ≤ fatBudget := by
  have := unweighted_window; unfold fatBudget; linarith

/-- Proposition `app:surg:prop:bottom`(ii)(a): if the fat surfaces of each size `n = 26 + 2i`
weigh at most `12 · 4.88^(n-1) x₁^n`, and the bottom at most `5.07·10⁻¹¹`, then the fat
part is at most `6.87·10⁻³`. -/
theorem window_weighted (w : ℕ → ℚ) (b0 : ℚ) (hb : b0 ≤ bottom)
    (hw : ∀ i ∈ window, w i ≤ 12 * muW ^ (25 + 2 * i) * x1 ^ (26 + 2 * i)) :
    b0 + (window.map w).sum ≤ fatBudget := by
  have h := List.sum_le_sum hw
  have := weighted_fits
  unfold windowSum at this
  linarith

/-- Proposition `app:surg:prop:bottom`(ii)(b): the same with at most `3 · 4.09^(n-1)` fat
surfaces of each size through a link, each of weight at most `4 (r₀ x₁)^n`. -/
theorem window_unweighted (w : ℕ → ℚ) (b0 : ℚ) (hb : b0 ≤ bottom)
    (hw : ∀ i ∈ window, w i ≤ 12 * muU ^ (25 + 2 * i) * (r0 * x1) ^ (26 + 2 * i)) :
    b0 + (window.map w).sum ≤ fatBudget := by
  have h := List.sum_le_sum hw
  have := unweighted_fits
  unfold windowSum at this
  linarith

/-- The count form of (b): `3 μ^(n-1)` surfaces, each of weight at most `4 (r₀x₁)^n`. -/
theorem count_to_weight (N μ b : ℚ) (n : ℕ) (hN : N ≤ 3 * μ ^ (n - 1)) (hb : 0 ≤ b) :
    N * (4 * b ^ n) ≤ 12 * μ ^ (n - 1) * b ^ n := by
  have : 0 ≤ 4 * b ^ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hN this]

end YangMills.FatWindow
