import Mathlib
import YangMills.MeetingPoint

/-!
# Every polymer with one meeting point (Section `app:surg:sec:allmeet`)

The core through the meeting point, the discount for each piece of Bhattacharjee's cut, the hub
and its forest of pieces, and the doubled surfaces. This module checks the exact arithmetic.

* `join_simple_two`, `join_simple_three`, `join_fourtwo`, `join_three_fails`
  (Lemma `app:surg:lem:join`) : the discount `η = 13/5` at every form of a seam; `η = 3` fails.
* `four_over_eta` (Lemma `app:surg:lem:meetfactor`) : `4/η > 1`.
* `linktrees_conds`, `zl_fixed`, `iso_far`, `zl_far` (Lemma `app:surg:lem:linktrees`) : the tree
  sums and the link-weighted tree sums at `(66/10⁴, 0)` and `(9/1000, 1/100)`.
* `tail_mono_gen` : `2n z^n ≤ 2N z^N` for `n ≥ N` once `(N+1) z ≤ N`.
* `minmeet_bound` (Theorem `app:surg:thm:minmeet`) : `P_ex + S_K (64 (5x)^32 + 16192 (5x)^2024)`.
* `g_step_gen`, `g_ratio`, `beyond_tail`, `beyond_far`, `beyond_total`
  (Theorem `app:surg:thm:beyondcore`) : `g` decreases from `32` on, and the three parts.
* `crowd24` (Proposition `app:surg:prop:crowd24`), `allmeet_total`, `allmeet_budget`,
  `allmeet_strip` (Theorem `app:surg:thm:allmeet`, Corollary `app:surg:cor:allmeet`).
* `doubled_cube_nofold`, `even_weight_eight` (Lemma `app:surg:lem:doubled`), `doubled_bound`
  (Proposition `app:surg:prop:doubled`).
-/

namespace YangMills.AllMeet

open YangMills.SurfaceGrowth YangMills.Surgery YangMills.FatWindow YangMills.ThreeSheets YangMills.MeetingPoint

/-! ### The joining discount -/

/-- The discount per piece. -/
def eta : ℚ := 13 / 5

/-- Two sheets, `M_x = M_y`: masses `2/3` (`r = 0`) and `1/6` twice (`r = 1`). -/
theorem join_simple_two : (2 : ℚ) / 3 + 2 * (1 / 6) * eta = 23 / 15 ∧ (23 : ℚ) / 15 ≤ 5 / 3 := by
  unfold eta; norm_num

/-- Three sheets, `M_x = M_y`: masses `1/3`, `1/12` six times, `1/48` eight times. -/
theorem join_simple_three :
    (1 : ℚ) / 3 + 6 * (1 / 12) * eta + 8 * (1 / 48) * eta ^ 2 = 69 / 25 ∧ (69 : ℚ) / 25 ≤ 3 := by
  unfold eta; norm_num

/-- A `4`-cycle and a common pair: `5/6` apart and `5/6` joined; equality at `η = 13/5`. -/
theorem join_fourtwo : (5 : ℚ) / 6 * (1 + eta) = 3 := by unfold eta; norm_num

/-- `η = 3` is not allowed by the `4`-cycle form. -/
theorem join_three_fails : (3 : ℚ) < 5 / 6 * (1 + 3) := by norm_num

/-- The masses of a simple seam with two sheets add up to `1`. -/
theorem masses_simple_two : cm 2 * (1 + 2 * (1 / 4)) = 1 := by
  unfold cm; norm_num [Nat.factorial]

theorem four_over_eta : 1 < 4 / eta := by unfold eta; norm_num

/-! ### Trees weighted by their links -/

/-- `Σ_{n ≤ 22} 24 n N_p(n) x^n`. -/
def exactGL (x : ℚ) : ℚ := (counts.map fun p => 24 * (p.1 : ℚ) * (p.2 : ℚ) * x ^ p.1).sum

/-- `G_L(Y,s)` (here `GLw`), with `ϱ^2024 ≤ ϱ^244` and `ϱ^2025 ≤ ϱ^245`. -/
def GLw (Y s : ℚ) : ℚ :=
  exactGL (xI Y s) + 24 * kappa *
    (24 * rhoI Y s ^ 24 / (1 - rhoI Y s ^ 2) + 2 * rhoI Y s ^ 26 / (1 - rhoI Y s ^ 2) ^ 2
      + 2024 * rhoI Y s ^ 244 / (1 - rhoI Y s) + rhoI Y s ^ 245 / (1 - rhoI Y s) ^ 2)

def HL (Y s : ℚ) : ℚ :=
  48 * bottom * max 1 ((fI Y / f1) ^ 48) / (1 - s) ^ 24 + 624 / 5 * cI Y * (5 * xI Y s) ^ 26

/-- `H³_L(Y,s)`, with `(5x)^2024 ≤ (5x)^244`. -/
def H3L (Y s : ℚ) : ℚ :=
  19200 * cI Y ^ 2 / 5 ^ 6 * (5 * xI Y s) ^ 20 + 48576 * cI Y ^ 2 / 5 * (5 * xI Y s) ^ 244

def NL (Y s : ℚ) : ℚ := GLw Y s + HL Y s + H3L Y s

def qL (Y s : ℚ) : ℚ := NL Y s / fI Y * (1 / 2 + Y / 6)

/-- The conditions of Lemma `app:surg:lem:linktrees` at `(66/10⁴, 0)`. -/
theorem linktrees_conds : 27 / 26 * (5 * xI Yi 0) < 1 ∧ (21 / 20) ^ 2 * (5 * xI Yi 0) < 1 ∧
    qL Yi 0 < 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Lemma `app:surg:lem:linktrees` at `(66/10⁴, 0)`: `N_L/(1-q) ≤ 1719/5000`. -/
theorem zl_fixed : NL Yi 0 / (1 - qL Yi 0) ≤ 1719 / 5000 := by decide +kernel

/-- The tree sums at `(66/10⁴, 0)` are below `Z₁ = 6273/10⁶`. -/
theorem z1_le : (62726 : ℚ) / 10000000 ≤ 6273 / 1000000 := by norm_num

def Yf : ℚ := 9 / 1000
def sf : ℚ := 1 / 100

/-- Theorem `app:surg:thm:iso` at `(9/1000, 1/100)`. -/
theorem iso_far_conds : 5 * xI Yf sf ≤ 20 / 21 ∧ rhoI Yf sf < 1 ∧
    27 / 26 * (5 * xI Yf sf) < 1 ∧ (21 / 20) ^ 2 * (5 * xI Yf sf) < 1 ∧ qL Yf sf < 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem iso_far : GI Yf sf + HI Yf sf + H3I Yf sf ≤ 841 / 100000 := by decide +kernel

theorem iso_far_le : (841 : ℚ) / 100000 ≤ Yf := by norm_num [Yf]

theorem zl_far : NL Yf sf / (1 - qL Yf sf) ≤ 251 / 500 := by decide +kernel

/-! ### Supports minimal at their meeting point -/

/-- `2n z^n ≤ 2N z^N` for every `n ≥ N` once `(N+1) z ≤ N`. -/
theorem tail_mono_gen (z : ℚ) (N : ℕ) (h0 : 0 ≤ z) (h1 : ((N : ℚ) + 1) * z ≤ N) :
    ∀ n : ℕ, N ≤ n → 2 * (n : ℚ) * z ^ n ≤ 2 * (N : ℚ) * z ^ N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih =>
    have hk' : (N : ℚ) ≤ k := by exact_mod_cast hk
    have hz1 : z ≤ 1 := by nlinarith
    have hkz : ((k : ℚ) + 1) * z ≤ k := by nlinarith
    have hzk : 0 ≤ z ^ k := pow_nonneg h0 k
    have : 2 * ((k : ℚ) + 1) * z ^ (k + 1) ≤ 2 * (k : ℚ) * z ^ k := by
      calc 2 * ((k : ℚ) + 1) * z ^ (k + 1) = 2 * z ^ k * (((k : ℚ) + 1) * z) := by ring
        _ ≤ 2 * z ^ k * k := by apply mul_le_mul_of_nonneg_left hkz; positivity
        _ = 2 * (k : ℚ) * z ^ k := by ring
    push_cast
    linarith

theorem y5_decay32 : ((32 : ℚ) + 1) * y5 ≤ 32 := by
  unfold y5 tB Psi; norm_num

/-- `2n (5x)^n ≤ 64 (5x)^32` for `n ≥ 32`. -/
theorem tail32 : ∀ n : ℕ, 32 ≤ n → 2 * (n : ℚ) * y5 ^ n ≤ 64 * y5 ^ 32 := by
  intro n hn
  have h := tail_mono_gen y5 32 y5_pos (by exact_mod_cast y5_decay32) n hn
  have e : 2 * ((32 : ℕ) : ℚ) * y5 ^ 32 = 64 * y5 ^ 32 := by norm_num
  linarith

/-- Theorem `app:surg:thm:minmeet`, with `(5x)^2024 ≤ (5x)^244`. -/
theorem minmeet_bound :
    8898 / 10 ^ 16 + 434016 / 10 ^ 7 * (64 * y5 ^ 32 + 16192 * y5 ^ 244) < (103233 : ℚ) / 10 ^ 8 := by
  unfold y5 tB Psi; norm_num

/-! ### Supports beyond their core -/

def Z1 : ℚ := 6273 / 1000000
def fZ : ℚ := 1 + Z1 / 2 + Z1 ^ 2 / 12
def hZ : ℚ := 1719 / 5000 * (1 / 2 + Z1 / 6)

/-- `g(s) = 2s (5x)^s (f^{2s} - 1 + h f^{2s-1})`, written with `F = f²` and `c = h/f`. -/
def gS (y F c : ℚ) (s : ℕ) : ℚ := 2 * (s : ℚ) * y ^ s * ((1 + c) * F ^ s - 1)

theorem gS_eq (s : ℕ) (hs : 1 ≤ s) :
    gS y5 (fZ ^ 2) (hZ / fZ) s = 2 * (s : ℚ) * y5 ^ s * (fZ ^ (2 * s) - 1 + hZ * fZ ^ (2 * s - 1)) := by
  have hf : fZ ≠ 0 := by unfold fZ Z1; norm_num
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  unfold gS
  have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [e, ← pow_mul]
  field_simp
  ring

/-- One step: `g(s+1) ≤ g(s)` for `s ≥ 32` when `(33/32)² y F ≤ 1`, by Bernoulli's inequality. -/
theorem g_step_gen (y F c : ℚ) (hy : 0 ≤ y) (hF : 1 ≤ F) (hc : 0 ≤ c) (hr : (33 / 32) ^ 2 * y * F ≤ 1)
    (s : ℕ) (hs : 32 ≤ s) : gS y F c (s + 1) ≤ gS y F c s := by
  unfold gS
  have hs' : (32 : ℚ) ≤ s := by exact_mod_cast hs
  have hspos : (0 : ℚ) < s := by linarith
  set P := F ^ s with hPdef
  have bern : 1 + (s : ℚ) * (F - 1) ≤ P := by
    have := one_add_mul_le_pow (show (-2 : ℚ) ≤ F - 1 by linarith) s
    simpa [hPdef] using this
  have hP1 : 1 ≤ P := by nlinarith
  have hX : 0 ≤ (1 + c) * P - 1 := by nlinarith
  have hFs : F ^ (s + 1) = P * F := by rw [pow_succ]
  -- `s ((1+c) P F - 1) ≤ F (s+1) ((1+c) P - 1)`
  have key : (s : ℚ) * ((1 + c) * (P * F) - 1) ≤ F * ((s : ℚ) + 1) * ((1 + c) * P - 1) := by
    have h1 : F * ((s : ℚ) + 1) - s ≤ P * F := by nlinarith
    have hPF : 0 ≤ P * F := by positivity
    have h2 : P * F ≤ (1 + c) * (P * F) := by nlinarith [mul_nonneg hc hPF]
    nlinarith
  have hsq : y * F * ((s : ℚ) + 1) ^ 2 ≤ (s : ℚ) ^ 2 := by
    have h3 : ((s : ℚ) + 1) ≤ 33 / 32 * s := by linarith
    have h4 : ((s : ℚ) + 1) ^ 2 ≤ (33 / 32) ^ 2 * (s : ℚ) ^ 2 := by nlinarith
    have hyF : 0 ≤ y * F := by positivity
    nlinarith
  have hys : 0 ≤ y ^ s := pow_nonneg hy s
  rw [hFs]
  have hA : (s : ℚ) * (2 * ((↑(s + 1) : ℚ)) * y ^ (s + 1) * ((1 + c) * (P * F) - 1))
      ≤ (s : ℚ) * (2 * (s : ℚ) * y ^ s * ((1 + c) * P - 1)) := by
    push_cast
    calc (s : ℚ) * (2 * ((s : ℚ) + 1) * y ^ (s + 1) * ((1 + c) * (P * F) - 1))
        = 2 * ((s : ℚ) + 1) * y ^ (s + 1) * ((s : ℚ) * ((1 + c) * (P * F) - 1)) := by ring
      _ ≤ 2 * ((s : ℚ) + 1) * y ^ (s + 1) * (F * ((s : ℚ) + 1) * ((1 + c) * P - 1)) := by
          apply mul_le_mul_of_nonneg_left key; positivity
      _ = 2 * y ^ s * ((1 + c) * P - 1) * (y * F * ((s : ℚ) + 1) ^ 2) := by ring
      _ ≤ 2 * y ^ s * ((1 + c) * P - 1) * (s : ℚ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left hsq; positivity
      _ = (s : ℚ) * (2 * (s : ℚ) * y ^ s * ((1 + c) * P - 1)) := by ring
  exact le_of_mul_le_mul_left hA hspos

/-- `g(s+1)/g(s) ≤ (33/32)² 5x f² < 0.837` for `s ≥ 32`. -/
theorem g_ratio : (33 / 32) ^ 2 * y5 * fZ ^ 2 < 837 / 1000 := by
  unfold y5 tB Psi fZ Z1; norm_num

theorem g_mono : ∀ s : ℕ, 32 ≤ s → gS y5 (fZ ^ 2) (hZ / fZ) s ≤ gS y5 (fZ ^ 2) (hZ / fZ) 32 := by
  have hy : 0 ≤ y5 := y5_pos
  have hF : 1 ≤ fZ ^ 2 := by unfold fZ Z1; norm_num
  have hc : 0 ≤ hZ / fZ := by unfold hZ fZ Z1; norm_num
  have hr : (33 / 32) ^ 2 * y5 * fZ ^ 2 ≤ 1 := by linarith [g_ratio]
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact le_refl _
  | succ k hk ih => exact le_trans (g_step_gen _ _ _ hy hF hc hr k hk) ih

/-- `S_H g(32) ≤ 8.4839312·10⁻⁴`, with `S_H ≤ 8255733/10⁸`. -/
theorem beyond_tail :
    8255733 / 10 ^ 8 * (64 * y5 ^ 32 * (fZ ^ 64 - 1 + hZ * fZ ^ 63)) ≤ (84839312 : ℚ) / 10 ^ 11 := by
  unfold y5 tB Psi fZ hZ Z1; norm_num

def Zs : ℚ := 841 / 100000
def fs : ℚ := 1 + Zs / 2 + Zs ^ 2 / 12
def hs : ℚ := 251 / 500 * (1 / 2 + Zs / 6)
def qs : ℚ := y5 / (99 / 100) * fs ^ 2

/-- The supports with at least `2024` plaquettes. -/
theorem beyond_far : qs < 1 ∧
    (99 / 100 : ℚ) ^ 2024 * (4 * (8255733 / 10 ^ 8)) * (2 * qs * (1 + hs) / (1 - qs) ^ 2)
      ≤ 23117 / 10 ^ 12 := by
  unfold qs fs hs Zs y5 tB Psi; constructor <;> decide +kernel

/-- Theorem `app:surg:thm:beyondcore`. -/
theorem beyond_total : (18374 : ℚ) / 10 ^ 13 + 84839312 / 10 ^ 11 + 23117 / 10 ^ 12 < 84842 / 10 ^ 8 := by
  norm_num

/-! ### Twenty-four plaquettes, and the assembly -/

/-- Proposition `app:surg:prop:crowd24`. -/
theorem crowd24 : (49300724 : ℚ) / 10 ^ 19 + 38331590 / 10 ^ 19 < 87633 / 10 ^ 16 := by norm_num

/-- Theorem `app:surg:thm:allmeet`. -/
theorem allmeet_total : (87633 : ℚ) / 10 ^ 16 + 103233 / 10 ^ 8 + 84842 / 10 ^ 8 < 18808 / 10 ^ 7 := by
  norm_num

/-- Corollary `app:surg:cor:allmeet`. -/
theorem allmeet_budget : (18808 : ℚ) / 10 ^ 7 + 659 / 10 ^ 5 < 848 / 10 ^ 5 := by norm_num

theorem allmeet_strip :
    (65199 : ℚ) / 10000000 + 38631 / 10 ^ 13 + 18808 / 10 ^ 7 + 659 / 10 ^ 5 < 3 / 200 := by
  norm_num

/-! ### Doubled surfaces -/

/-- Lemma `app:surg:lem:doubled` for the unit cube (admissible pairings, no folds):
`(2/3)^12 (3^8 + 1 - 2^5 4^2)`. -/
theorem doubled_cube_nofold :
    (2 / 3 : ℚ) ^ 12 * (3 ^ 8 + 1 - 2 ^ 5 * 4 ^ 2) = 24780800 / 531441 := by norm_num

/-- `Σ_{|p| even} 4^{V-|p|} 2^{|p|} = (6^V + 2^V)/2` at `V = 8`. -/
theorem even_weight_eight :
    ((List.range 5).map fun i => Nat.choose 8 (2 * i) * 4 ^ (8 - 2 * i) * 2 ^ (2 * i)).sum
      * 2 = 6 ^ 8 + 2 ^ 8 := by decide

/-- `h(2) = 9b/(48u) < 0.7613`. -/
theorem h_two : 9 * bW / (48 * uL) < 7613 / 10000 := by norm_num [bW, uL]

/-- `y = (16/9) h(2) t² Ψ²`: the `2^{2n}` admissible pairings, each with `c(2)^{2n} ρ(2)^n`. -/
def yD : ℚ := 16 / 9 * (7613 / 10000) * tB ^ 2 * Psi ^ 2

/-- Proposition `app:surg:prop:doubled`, with `h(2) ≤ 0.7613` and `ϱ^2024 ≤ ϱ^244`. -/
theorem doubled_bound : mu * yD < 1 ∧
    exactG yD + 12 * kappa * ((mu * yD) ^ 24 / (1 - (mu * yD) ^ 2) + (mu * yD) ^ 244 / (1 - mu * yD))
      < 56 / 10 ^ 9 := by
  constructor <;> decide +kernel

/-- What is left: `6.59·10⁻³` less the doubled surfaces. -/
theorem left_after_doubled : (659 : ℚ) / 10 ^ 5 - 56 / 10 ^ 9 > 6589 / 10 ^ 6 := by norm_num

end YangMills.AllMeet
