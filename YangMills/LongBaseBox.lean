import Mathlib
import YangMills.JunctionSplit

/-!
# A longer base box at the end of the first strip (Section `app:surg:sec:longbox`)

On the base box `2¹⁰ T_*` the length of the box pays for the polymers that wrap around it, so the
decay weight per plaquette in the Kotecký–Preiss criterion drops from `13/2500` to `10⁻⁵`, and the
activity at the end of the first strip from `0.15315` to `t' = 0.15236`. This module checks the
arithmetic of Lemma `app:surg:lem:longbox`, Proposition `app:surg:prop:longbox` and Corollary
`app:surg:cor:longbox`.

* `box_sizes`, `wrap_long` : `6 L³ (M+1) e^{-4 d' M} < 10⁻⁹` at `M = 2¹⁰·2024`, `L = 2M`, `d' = 10⁻⁵`.
* `exp_c_le`, `t_le_long` : `e^{α+d'} ≤ 1.0304649` and `t' = a_{1/2} e^{α+d'} ≤ 0.15236`.
* `long_conds`, `long_hub_mono`, `long_root_mono` : the hypotheses of Theorem `app:surg:thm:split`.
* `long_iso`, `long_child`, `long_fixed`, `long_pimin`, `long_root`, `long_total`, `long_strip` :
  the fixed point at `U = 89/10⁴`, the root sum below `8.0017·10⁻³`, and the allowance `6.99·10⁻³`.
-/

namespace YangMills.LongBaseBox

open YangMills.SurfaceGrowth YangMills.Surgery YangMills.FatWindow YangMills.ThreeSheets
  YangMills.MeetingPoint YangMills.AllMeet YangMills.MeetingNodes YangMills.JunctionSplit

/-! ### The wrapping polymers on the longer box -/

theorem box_sizes : (2 : ℕ) ^ 10 * 2024 = 2072576 ∧ 2 * 2072576 = 4145152 ∧
    4 * (2072576 : ℚ) / 100000 = 64 * (129536 / 100000) := by
  norm_num

/-- Lemma `app:surg:lem:longbox`: `6 L³ (M+1) e^{-4 d' M} < 10⁻⁹`. -/
theorem wrap_long :
    6 * (4145152 : ℝ) ^ 3 * 2072577 * Real.exp (-(4 * 2072576 / 100000)) < 1 / 10 ^ 9 := by
  have ht := YangMills.CentreTwists.exp_ge_taylor (129536 / 100000) (by norm_num)
  have hc : (365 / 100 : ℝ) ≤ YangMills.CentreTwists.taylor7 (129536 / 100000) := by
    unfold YangMills.CentreTwists.taylor7; norm_num
  have hpow : Real.exp (4 * 2072576 / 100000) = Real.exp (129536 / 100000) ^ 64 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hc64 : (365 / 100 : ℝ) ^ 64 ≤ Real.exp (4 * 2072576 / 100000) := by
    rw [hpow]; exact pow_le_pow_left₀ (by norm_num) (hc.trans ht) 64
  have hpos : 0 < Real.exp (4 * 2072576 / 100000) := Real.exp_pos _
  have hkey : 6 * (4145152 : ℝ) ^ 3 * 2072577 < 1 / 10 ^ 9 * (365 / 100 : ℝ) ^ 64 := by norm_num
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]
  nlinarith

/-- The single rise of `(A₁₀)` on the first strip is far below the budget `1.664·10⁻⁴`. -/
theorem rise_long : (1 : ℚ) / 10 ^ 9 < 1664 / 10 ^ 7 := by norm_num

/-! ### The activity -/

def Ehi2 : ℚ := 10304649 / 10 ^ 7

/-- `e^{α+d'} ≤ 1.0304649` for `α = 3/100`, `d' = 10⁻⁵`, from the Taylor bound of order `8`. -/
theorem exp_c_le : Real.exp (3 / 100 + 1 / 100000) ≤ (Ehi2 : ℝ) := by
  have hx : |(3 / 100 + 1 / 100000 : ℝ)| ≤ 1 := by norm_num [abs_of_nonneg]
  have h := Real.exp_bound hx (n := 8) (by norm_num)
  have h' := (abs_sub_le_iff.mp h).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h'
  norm_num [abs_of_nonneg] at h'
  norm_num [Ehi2]
  linarith

/-- `t' = a_{1/2} e^{α+d'} ≤ 0.15236`, with the enclosure of `a_{1/2}` of `ly:prop:surfgas`. -/
theorem t_le_long : (73923993645551 / 500000000000000 : ℚ) * Ehi2 ≤ 15236 / 100000 := by
  norm_num [Ehi2]

def tP : ℚ := 15236 / 100000

theorem tP_le : tP ≤ tB := by unfold tP tB; norm_num

/-! ### The node functions at the activity `t'` -/

def xP (Y s : ℚ) : ℚ := tP * Psi ^ 2 * fI Y ^ 2 / (1 - s)
def rhoP (Y s : ℚ) : ℚ := mu * xP Y s
def GP (Y s : ℚ) : ℚ :=
  exactG (xP Y s) + 12 * kappa * (rhoP Y s ^ 24 / (1 - rhoP Y s ^ 2) + rhoP Y s ^ 244 / (1 - rhoP Y s))
def HP (Y s : ℚ) : ℚ :=
  bottom * max 1 ((fI Y / f1) ^ 48) / (1 - s) ^ 24 + 12 / 5 * cI Y * (5 * xP Y s) ^ 26
def H3P (Y s : ℚ) : ℚ :=
  480 * cI Y ^ 2 / 5 ^ 6 * (5 * xP Y s) ^ 20 + 12 * cI Y ^ 2 / 5 * (5 * xP Y s) ^ 244

def UL : ℚ := 89 / 10000
def ysP : ℚ := 5 * tP * Psi ^ 2 / (1 - sN)
def FL : ℚ := fI UL ^ 2
def SKc : ℚ := 434016 / 10 ^ 7

/-- `Π_min(s)` at `t'`: the exact parts of `app:surg:prop:crnodes` and the tail of
Theorem `app:surg:thm:minmeet` at `y_s = 5 t' Ψ² / (1 - s)`. -/
def PiminP : ℚ := 41960 / 10 ^ 13 + 95903 / 10 ^ 16 + SKc * (64 * ysP ^ 32 + 16192 * ysP ^ 244)

def McP : ℚ :=
  epsS * fI UL ^ 60 / (1 - sN) ^ 30 + SHc * (64 * (ysP * FL) ^ 32 + 16192 * (ysP * FL) ^ 244)

def MrP : ℚ :=
  PiminP + epsS * (fI UL ^ 60 - 1) / (1 - sN) ^ 30
    + SHc * (64 * ysP ^ 32 * (fI UL ^ 64 - 1) + 16192 * (ysP * FL) ^ 244)

theorem ysP_FL : ysP * FL = 5 * xP UL sN := by
  unfold ysP FL xP; ring

theorem ysP_pos : 0 ≤ ysP := by unfold ysP tP Psi sN; norm_num

theorem long_conds :
    5 * xP UL sN < 20 / 21 ∧ rhoP UL sN < 1 ∧ (33 / 32) ^ 2 * ysP * FL ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold xP fI UL sN tP Psi; norm_num
  · unfold rhoP mu xP fI UL sN tP Psi yv zv; norm_num
  · unfold ysP FL fI UL sN tP Psi; norm_num

theorem long_hub_mono :
    ∀ n : ℕ, 32 ≤ n → 2 * (n : ℚ) * (ysP * FL) ^ n ≤ 64 * (ysP * FL) ^ 32 := by
  intro n hn
  have h0 : 0 ≤ ysP * FL := by unfold FL; have := ysP_pos; positivity
  have h1 : ((32 : ℕ) + 1 : ℚ) * (ysP * FL) ≤ (32 : ℕ) := by
    unfold ysP FL fI UL sN tP Psi; norm_num
  have h := tail_mono_gen (ysP * FL) 32 h0 h1 n hn
  have e : 2 * ((32 : ℕ) : ℚ) * (ysP * FL) ^ 32 = 64 * (ysP * FL) ^ 32 := by norm_num
  linarith

theorem long_root_mono : ∀ n : ℕ, 32 ≤ n → gS ysP FL 0 n ≤ gS ysP FL 0 32 := by
  have hy : 0 ≤ ysP := ysP_pos
  have hF : 1 ≤ FL := by unfold FL fI UL; norm_num
  have hr : (33 / 32) ^ 2 * ysP * FL ≤ 1 := long_conds.2.2
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih => exact le_trans (g_step_gen _ _ _ hy hF (le_refl 0) hr k hk) ih

theorem gRootP_eq : gS ysP FL 0 32 = 64 * ysP ^ 32 * (fI UL ^ 64 - 1) := by
  unfold gS FL; ring

/-- The minimal tail decreases from `n = 32` on at `t'`. -/
theorem long_min_mono : ∀ n : ℕ, 32 ≤ n → 2 * (n : ℚ) * ysP ^ n ≤ 64 * ysP ^ 32 := by
  intro n hn
  have h1 : ((32 : ℕ) + 1 : ℚ) * ysP ≤ (32 : ℕ) := by unfold ysP sN tP Psi; norm_num
  have h := tail_mono_gen ysP 32 ysP_pos h1 n hn
  have e : 2 * ((32 : ℕ) : ℚ) * ysP ^ 32 = 64 * ysP ^ 32 := by norm_num
  linarith

/-! ### Proposition `app:surg:prop:longbox` -/

theorem long_iso : GP UL sN + HP UL sN + H3P UL sN < 63971 / 10 ^ 7 := by
  decide +kernel

theorem long_child : McP < 249463 / 10 ^ 8 := by
  unfold McP epsS SHc ysP FL fI UL sN tP Psi; decide +kernel

theorem long_fixed : GP UL sN + HP UL sN + H3P UL sN + McP ≤ UL := by
  have h1 := long_iso
  have h2 := long_child
  have : (63971 : ℚ) / 10 ^ 7 + 249463 / 10 ^ 8 ≤ UL := by unfold UL; norm_num
  linarith

theorem long_pimin : PiminP < 98665 / 10 ^ 8 := by
  unfold PiminP SKc ysP sN tP Psi; decide +kernel

theorem long_root : MrP < 160451 / 10 ^ 8 := by
  unfold MrP PiminP SKc epsS SHc ysP FL fI UL sN tP Psi; decide +kernel

theorem long_total : GP UL sN + HP UL sN + H3P UL sN + MrP < 80017 / 10 ^ 7 := by
  have h1 := long_iso
  have h2 := long_root
  have : (63971 : ℚ) / 10 ^ 7 + 160451 / 10 ^ 8 < 80017 / 10 ^ 7 := by norm_num
  linarith

/-- Corollary `app:surg:cor:longbox`: the allowance `6.99·10⁻³` below `W = 3/200`. -/
theorem long_strip : (80017 : ℚ) / 10 ^ 7 + 699 / 10 ^ 5 < 3 / 200 := by norm_num

/-- The allowance grows from `5.39·10⁻³` to `6.99·10⁻³`. -/
theorem long_gain : (699 : ℚ) / 10 ^ 5 - 539 / 10 ^ 5 = 16 / 10 ^ 4 := by norm_num

end YangMills.LongBaseBox
