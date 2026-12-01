import Mathlib
import YangMills.AllMeet

/-!
# Pieces in which seams meet, as nodes of the tree (Section `app:surg:sec:nodes`)

Bhattacharjee's tree of unfolded pieces carries the pieces in which seams meet as nodes. At the
raised activity `x/(1-s)`, `s = 3/800`, this module checks the arithmetic of
Proposition `app:surg:prop:crnodes` and Corollary `app:surg:cor:nodes`.

* `nodes_conds`, `nodes_iso` : Theorem `app:surg:thm:iso` and Lemma `app:surg:lem:linktrees` at
  `(Y, s) = (3449/500000, 3/800)`.
* `nodes_zl` : the link-weighted tree sums, `N_L/(1-q) ≤ 121181/312500`.
* `nodes_minmeet` : the supports minimal at their meeting point, `< 1.1642085·10⁻³`.
* `ys_decay32`, `ys_ratio`, `nodes_g_mono`, `nodes_tail`, `nodes_far`, `nodes_beyond` : the
  supports beyond their core, `< 1.1277386·10⁻³`.
* `nodes_small` : the sizes up to `24` at the raised activity.
* `nodes_total`, `nodes_strip` : Proposition `app:surg:prop:crnodes` and
  Corollary `app:surg:cor:nodes`.

The exact parts of the sizes `26` to `30` (`9.8233·10⁻¹³` and `2.2074·10⁻⁹`) are sums over the
classes found by the search of Proposition `app:surg:prop:starsearch`, computed in exact
rational arithmetic outside Lean.
-/

namespace YangMills.MeetingNodes

open YangMills.SurfaceGrowth YangMills.Surgery YangMills.FatWindow YangMills.ThreeSheets
  YangMills.MeetingPoint YangMills.AllMeet

def sN : ℚ := 3 / 800
def YN : ℚ := 3449 / 500000

/-- The hypotheses of Theorem `app:surg:thm:iso` and Lemma `app:surg:lem:linktrees` at `(Y, s)`. -/
theorem nodes_conds : 5 * xI YN sN ≤ 20 / 21 ∧ rhoI YN sN < 1 ∧
    27 / 26 * (5 * xI YN sN) < 1 ∧ (21 / 20) ^ 2 * (5 * xI YN sN) < 1 ∧
    qL YN sN < 163 / 1000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `G + H + H³ < 6.8978198·10⁻³ ≤ Y` at `(Y, s)`. -/
theorem nodes_iso : GI YN sN + HI YN sN + H3I YN sN < 68978198 / 10 ^ 10 ∧
    (68978198 : ℚ) / 10 ^ 10 ≤ YN ∧ (68978198 : ℚ) / 10 ^ 10 ≤ 344891 / 50000000 := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · norm_num [YN]
  · norm_num

theorem nodes_zl : NL YN sN / (1 - qL YN sN) ≤ 121181 / 312500 := by decide +kernel

/-- `y = 5x/(1-s)`. -/
def ys : ℚ := y5 / (1 - sN)

theorem ys_pos : 0 ≤ ys := by unfold ys sN; have := y5_pos; positivity

theorem ys_decay32 : ((32 : ℚ) + 1) * ys ≤ 32 := by
  unfold ys y5 sN tB Psi; norm_num

theorem ys_tail32 : ∀ n : ℕ, 32 ≤ n → 2 * (n : ℚ) * ys ^ n ≤ 64 * ys ^ 32 := by
  intro n hn
  have h := tail_mono_gen ys 32 ys_pos (by exact_mod_cast ys_decay32) n hn
  have e : 2 * ((32 : ℕ) : ℚ) * ys ^ 32 = 64 * ys ^ 32 := by norm_num
  linarith

/-- Theorem `app:surg:thm:minmeet` at the raised activity, with `y^2024 ≤ y^244`. -/
theorem nodes_minmeet :
    98233 / 10 ^ 17 + 434016 / 10 ^ 7 * (64 * ys ^ 32 + 16192 * ys ^ 244)
      < (11642085 : ℚ) / 10 ^ 10 := by
  unfold ys y5 sN tB Psi; decide +kernel

def ZN : ℚ := 344891 / 50000000
def fN : ℚ := 1 + ZN / 2 + ZN ^ 2 / 12
def hN : ℚ := 121181 / 312500 * (1 / 2 + ZN / 6)

theorem ys_ratio : (33 / 32) ^ 2 * ys * fN ^ 2 < 841 / 1000 := by
  unfold ys y5 sN tB Psi fN ZN; norm_num

theorem nodes_g_mono :
    ∀ n : ℕ, 32 ≤ n → gS ys (fN ^ 2) (hN / fN) n ≤ gS ys (fN ^ 2) (hN / fN) 32 := by
  have hy : 0 ≤ ys := ys_pos
  have hF : 1 ≤ fN ^ 2 := by unfold fN ZN; norm_num
  have hc : 0 ≤ hN / fN := by unfold hN fN ZN; norm_num
  have hr : (33 / 32) ^ 2 * ys * fN ^ 2 ≤ 1 := by linarith [ys_ratio]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih => exact le_trans (g_step_gen _ _ _ hy hF hc hr k hk) ih

theorem gN_eq :
    gS ys (fN ^ 2) (hN / fN) 32 = 64 * ys ^ 32 * (fN ^ 64 - 1 + hN * fN ^ 63) := by
  have hf : fN ≠ 0 := by unfold fN ZN; norm_num
  unfold gS
  field_simp
  ring

/-- `S_H g(32)` at the raised activity. -/
theorem nodes_tail :
    8255733 / 10 ^ 8 * (64 * ys ^ 32 * (fN ^ 64 - 1 + hN * fN ^ 63)) ≤ (10813483 : ℚ) / 10 ^ 10 := by
  unfold ys y5 sN tB Psi fN hN ZN; decide +kernel

/-- The supports with at least `2024` plaquettes, from `s₁ = 1/100` with the factor
`((1 - s₁)/(1 - s))^2024`. -/
theorem nodes_far : qs < 1 ∧
    ((99 / 100) / (1 - sN)) ^ 2024 * (4 * (8255733 / 10 ^ 8)) * (2 * qs * (1 + hs) / (1 - qs) ^ 2)
      ≤ (46388 : ℚ) / 10 ^ 9 := by
  unfold qs fs hs Zs y5 sN tB Psi; constructor <;> decide +kernel

theorem nodes_beyond :
    (220740 : ℚ) / 10 ^ 14 + 10813483 / 10 ^ 10 + 46388 / 10 ^ 9 < 11277386 / 10 ^ 10 := by
  norm_num

/-- The sizes `n ≤ 22` and `n = 24` at the raised activity. -/
theorem nodes_small :
    (38631 : ℚ) / 10 ^ 13 / (1 - sN) ^ 22 < 41960 / 10 ^ 13 ∧
    (87633 : ℚ) / 10 ^ 16 / (1 - sN) ^ 24 < 95903 / 10 ^ 16 := by
  unfold sN; constructor <;> norm_num

/-- Proposition `app:surg:prop:crnodes`: the known parts of `Φ^cr(3/800)`. -/
theorem nodes_total :
    (41960 : ℚ) / 10 ^ 13 + 95903 / 10 ^ 16 + 11642085 / 10 ^ 10 + 11277386 / 10 ^ 10
      < 229196 / 10 ^ 8 := by
  norm_num

/-- Corollary `app:surg:cor:nodes`: with the remaining families at most `5.81·10⁻³`, the node sum
stays below `W = 3/200`. -/
theorem nodes_strip :
    (68978198 : ℚ) / 10 ^ 10 + 229196 / 10 ^ 8 + 581 / 10 ^ 5 < 3 / 200 := by
  norm_num

end YangMills.MeetingNodes
