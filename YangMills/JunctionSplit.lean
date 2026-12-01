import Mathlib
import YangMills.MeetingNodes

/-!
# Bhattacharjee's junction split (Section `app:surg:sec:split`)

D. Bhattacharjee's junction picture, read through the blocks of a support: when no block holds two
meeting sites, the blocks with a meeting point are hubs of the tree of pieces of Theorem
`app:surg:thm:iso`. This module checks the arithmetic of Proposition `app:surg:prop:split` and
Corollary `app:surg:cor:split` at `s = 3/800`, `U = 107/10⁴`.

* `split_conds` : the hypotheses of Theorem `app:surg:thm:split`.
* `split_eps` : `P'_ex / h_Z < 1.0667·10⁻⁸`.
* `split_hub_mono`, `split_root_mono` : the tails decrease from `n = 32` on.
* `split_iso`, `split_child`, `split_fixed` : the fixed point `G + H + H³ + M_c ≤ U`.
* `split_root`, `split_total`, `split_strip` : the root sum below `9.6003·10⁻³`, and the remaining
  allowance `5.39·10⁻³` below `W = 3/200`.

The exact parts `P'_ex` and `Π_min` are those of Theorem `app:surg:thm:beyondcore` and
Proposition `app:surg:prop:crnodes`.
-/

namespace YangMills.JunctionSplit

open YangMills.SurfaceGrowth YangMills.Surgery YangMills.FatWindow YangMills.ThreeSheets
  YangMills.MeetingPoint YangMills.AllMeet YangMills.MeetingNodes

def Us : ℚ := 107 / 10000
def SHc : ℚ := 8255733 / 10 ^ 8
def epsS : ℚ := 10667 / 10 ^ 12
def FU : ℚ := fI Us ^ 2
def Pimin : ℚ := 41960 / 10 ^ 13 + 95903 / 10 ^ 16 + 11642085 / 10 ^ 10

/-- The hubs hanging as children. -/
def Mc : ℚ :=
  epsS * fI Us ^ 60 / (1 - sN) ^ 30 + SHc * (64 * (ys * FU) ^ 32 + 16192 * (ys * FU) ^ 244)

/-- The hub at the root. -/
def Mr : ℚ :=
  Pimin + epsS * (fI Us ^ 60 - 1) / (1 - sN) ^ 30
    + SHc * (64 * ys ^ 32 * (fI Us ^ 64 - 1) + 16192 * (ys * FU) ^ 244)

theorem ys_FU : ys * FU = 5 * xI Us sN := by
  unfold ys FU xI y5; ring

theorem split_conds : 5 * xI Us sN < 20 / 21 ∧ rhoI Us sN < 1 ∧ (33 / 32) ^ 2 * ys * FU ≤ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold xI fI Us sN tB Psi; norm_num
  · unfold rhoI mu xI fI Us sN tB Psi yv zv; norm_num
  · unfold ys y5 FU fI Us sN tB Psi; norm_num

/-- `ε = P'_ex / h_Z`. -/
theorem split_eps : (18374 : ℚ) / 10 ^ 13 / hZ ≤ epsS := by
  unfold hZ Z1 epsS; norm_num

theorem split_hub_mono : ∀ n : ℕ, 32 ≤ n → 2 * (n : ℚ) * (ys * FU) ^ n ≤ 64 * (ys * FU) ^ 32 := by
  intro n hn
  have h0 : 0 ≤ ys * FU := by unfold FU; have := ys_pos; positivity
  have h1 : ((32 : ℕ) + 1 : ℚ) * (ys * FU) ≤ (32 : ℕ) := by
    unfold ys y5 FU fI Us sN tB Psi; norm_num
  have h := tail_mono_gen (ys * FU) 32 h0 h1 n hn
  have e : 2 * ((32 : ℕ) : ℚ) * (ys * FU) ^ 32 = 64 * (ys * FU) ^ 32 := by norm_num
  linarith

theorem split_root_mono : ∀ n : ℕ, 32 ≤ n → gS ys FU 0 n ≤ gS ys FU 0 32 := by
  have hy : 0 ≤ ys := ys_pos
  have hF : 1 ≤ FU := by unfold FU fI Us; norm_num
  have hr : (33 / 32) ^ 2 * ys * FU ≤ 1 := split_conds.2.2
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih => exact le_trans (g_step_gen _ _ _ hy hF (le_refl 0) hr k hk) ih

theorem gRoot_eq : gS ys FU 0 32 = 64 * ys ^ 32 * (fI Us ^ 64 - 1) := by
  unfold gS FU; ring

theorem split_iso : GI Us sN + HI Us sN + H3I Us sN < 753276 / 10 ^ 8 := by
  decide +kernel

theorem split_child : Mc < 311784 / 10 ^ 8 := by
  unfold Mc epsS SHc ys y5 FU fI Us sN tB Psi; decide +kernel

theorem split_fixed : GI Us sN + HI Us sN + H3I Us sN + Mc ≤ Us := by
  have h1 := split_iso
  have h2 := split_child
  have : (753276 : ℚ) / 10 ^ 8 + 311784 / 10 ^ 8 ≤ Us := by unfold Us; norm_num
  linarith

theorem split_root : Mr < 206751 / 10 ^ 8 := by
  unfold Mr Pimin epsS SHc ys y5 FU fI Us sN tB Psi; decide +kernel

/-- Proposition `app:surg:prop:split`. -/
theorem split_total : GI Us sN + HI Us sN + H3I Us sN + Mr < 96003 / 10 ^ 7 := by
  have h1 := split_iso
  have h2 := split_root
  have : (753276 : ℚ) / 10 ^ 8 + 206751 / 10 ^ 8 < 96003 / 10 ^ 7 := by norm_num
  linarith

/-- Corollary `app:surg:cor:split`. -/
theorem split_strip : (96003 : ℚ) / 10 ^ 7 + 539 / 10 ^ 5 < 3 / 200 := by norm_num

end YangMills.JunctionSplit
