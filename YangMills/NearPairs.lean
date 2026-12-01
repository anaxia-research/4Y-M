import Mathlib
import YangMills.LongBaseBox

/-!
# Two meeting points side by side (Section `app:surg:sec:near`)

At the activity `t' = 0.15236` of the longer base box, the supports with exactly two meeting points
that are corners of one plaquette, and that are minimal at them, weigh below `3.24748·10⁻³` per
link. This module checks the arithmetic of Proposition `app:surg:prop:near` and Corollary
`app:surg:cor:near`.

* `ysP_lt`, `lpsi_mono`, `near_dec` : `y_s < 0.78020`, `ℓ Ψ^ℓ` increases, and `(2n - σ) y_sⁿ`
  decreases from `n = 26` on for `σ ≤ 4`.
* `near_split`, `near_tail`, `near_value`, `near_bound` : the three sums `N_seam`, `N_two`, `N_dg`, and
  `R_near < 3.24748·10⁻³`.
* `near_strip` : the room `3.75·10⁻³` left at the end of the first strip.
* `near_example` : the two boxes with `26` plaquettes and `49` links.
-/

namespace YangMills.NearPairs

open YangMills.SurfaceGrowth YangMills.Surgery YangMills.FatWindow YangMills.ThreeSheets
  YangMills.MeetingPoint YangMills.AllMeet YangMills.MeetingNodes YangMills.JunctionSplit
  YangMills.LongBaseBox

/-- The joining discount `η = 13/5`. -/
def etaN : ℚ := 13 / 5

/-- The neighbours joined by a seam, with the rank gain at the seam (eight directions). -/
def Nseam : ℚ := 8 * (921887388 / 10 ^ 11)

/-- The neighbours joined by a link with two plaquettes (eight directions). -/
def Ntwo : ℚ := 8 * (30511515 / 10 ^ 10)

/-- The diagonal pairs (twenty-four positions). -/
def Ndg : ℚ := 11123666 / 10 ^ 8

/-- The bound `R_near` of Proposition `app:surg:prop:near`, with the exponent `e` of the large part. -/
def Rnear (e : ℕ) : ℚ :=
  etaN ^ 2 / 32 * (49 * Nseam / Psi ^ 3 + 48 * (Ntwo + Ndg) / Psi ^ 4) * ysP ^ 26
    + etaN ^ 2 / 8 * (4045 * Nseam / Psi ^ 3 + 4044 * (Ntwo + Ndg) / Psi ^ 4) * ysP ^ e

theorem ysP_lt : ysP < 78020 / 100000 := by
  unfold ysP tP Psi sN; norm_num

theorem ysP_le_one : ysP ≤ 1 := by
  have := ysP_lt; linarith

/-- `ℓ Ψ^ℓ` increases with `ℓ`, so `|L| Ψ^{|L|} ≤ (2n - σ₀) Ψ^{2n - σ₀}` when `|L| = 2n - σ ≤ 2n - σ₀`. -/
theorem lpsi_mono (a b : ℕ) (h : a ≤ b) : (a : ℚ) * Psi ^ a ≤ (b : ℚ) * Psi ^ b := by
  have hP : (1 : ℚ) ≤ Psi := by unfold Psi; norm_num
  have h1 : (a : ℚ) ≤ b := by exact_mod_cast h
  have h2 : Psi ^ a ≤ Psi ^ b := pow_le_pow_right₀ hP h
  have h3 : (0 : ℚ) ≤ Psi ^ a := by positivity
  have h4 : (0 : ℚ) ≤ b := by positivity
  calc (a : ℚ) * Psi ^ a ≤ b * Psi ^ a := mul_le_mul_of_nonneg_right h1 h3
    _ ≤ b * Psi ^ b := mul_le_mul_of_nonneg_left h2 h4

/-- `(2n - σ) y_sⁿ` decreases from `n = 26` on, for `σ ≤ 4`. -/
theorem near_dec (σ : ℚ) (hσ : σ ≤ 4) :
    ∀ n : ℕ, 26 ≤ n → (2 * (n : ℚ) - σ) * ysP ^ n ≤ (52 - σ) * ysP ^ 26 := by
  have hy0 : 0 ≤ ysP := ysP_pos
  have hyl := ysP_lt
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (26 : ℚ) ≤ k := by exact_mod_cast hk
    have hstep : (2 * ((k + 1 : ℕ) : ℚ) - σ) * ysP ≤ 2 * (k : ℚ) - σ := by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℚ) ≤ 2 * k - σ - 48 by linarith)
        (show (0 : ℚ) ≤ 1 - ysP by linarith)]
    calc (2 * ((k + 1 : ℕ) : ℚ) - σ) * ysP ^ (k + 1)
        = ((2 * ((k + 1 : ℕ) : ℚ) - σ) * ysP) * ysP ^ k := by ring
      _ ≤ (2 * (k : ℚ) - σ) * ysP ^ k := mul_le_mul_of_nonneg_right hstep (pow_nonneg hy0 k)
      _ ≤ (52 - σ) * ysP ^ 26 := ih

/-- The neighbour sums split consistently: `8 (seam part + two-plaquette part) = N'''_nb`. -/
theorem near_split : (9816020 : ℚ) / 10 ^ 8 ≤ Nseam + Ntwo ∧ Nseam + Ntwo ≤ 9816021 / 10 ^ 8 := by
  unfold Nseam Ntwo; constructor <;> norm_num

/-- Beyond `2024` plaquettes the exponent `2024` may be replaced by `244`. -/
theorem near_tail : Rnear 2024 ≤ Rnear 244 := by
  unfold Rnear
  have hy0 : 0 ≤ ysP := ysP_pos
  have hc : (0 : ℚ) ≤ etaN ^ 2 / 8 * (4045 * Nseam / Psi ^ 3 + 4044 * (Ntwo + Ndg) / Psi ^ 4) := by
    unfold etaN Nseam Ntwo Ndg Psi; norm_num
  have hp : ysP ^ 2024 ≤ ysP ^ 244 := pow_le_pow_of_le_one hy0 ysP_le_one (by norm_num)
  have := mul_le_mul_of_nonneg_left hp hc
  linarith

/-- Proposition `app:surg:prop:near`: `R_near < 3.24748·10⁻³`. -/
theorem near_value : Rnear 244 < 324748 / 10 ^ 8 := by
  unfold Rnear etaN Nseam Ntwo Ndg ysP tP Psi sN; decide +kernel

theorem near_bound : Rnear 2024 < 324748 / 10 ^ 8 :=
  lt_of_le_of_lt near_tail near_value

/-- Corollary `app:surg:cor:near`: `8.0017·10⁻³ + 3.24748·10⁻³ + 3.75·10⁻³ < 3/200`. -/
theorem near_strip : (80017 : ℚ) / 10 ^ 7 + 324748 / 10 ^ 8 + 375 / 10 ^ 5 < 3 / 200 := by
  norm_num

/-- The two boxes `[0,1]²×[0,2]` and `[0,1]×[0,2]×[-1,1]`: `10 + 16 = 26` plaquettes,
three seams with `m = 2`, and `|L| = 2·26 - 3 = 49` links. -/
theorem near_example :
    2 * (1 * 1 + 1 * 2 + 1 * 2) = (10 : ℕ) ∧ 2 * (1 * 2 + 1 * 2 + 2 * 2) = (16 : ℕ) ∧
    10 + 16 = (26 : ℕ) ∧ 2 * 26 - 3 * (2 - 1) = (49 : ℕ) := by
  norm_num

end YangMills.NearPairs
