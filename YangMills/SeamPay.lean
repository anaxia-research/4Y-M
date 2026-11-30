import Mathlib
import YangMills.FatWindow

/-!
# The seams pay for themselves (Section `app:surg:sec:seampay`)

In the exploration of a self-touching surface a link that already carries three plaquettes
becomes a seam and has only three candidates, so the step that makes the seam weighs
`3 · (1/5) · (5/3) = 1`. A potential on the states with no, one, two apart or two joined
pending links makes this exact, and bounds all self-touching surfaces at once. This module
checks the arithmetic of the section.

* `five_step`, `seam_step`, `double_seam` : the weights of a step.
* `phi_le_one`, `step_E`, `step_S`, `step_D`, `step_L` (Lemma `app:surg:lem:potential`) : the
  potential is at most `1` and decreases in expectation, for all parameters.
* `link_factor` (Theorem `app:surg:thm:seampay`) : `½ · 6 · ⅕ = ⅗`.
* `links_of_surface` : `4n = 2(|L| − σ) + 4σ` gives `|L| = 2n − σ`.
* `five_x1_lt`, `tail_mono`, `all_self` (Corollary `app:surg:cor:allself`) : all self-touching
  surfaces weigh below `5.0068·10⁻³` per link.
* `strip_fixed`, `strip_budget` (Theorem `app:surg:thm:crowded`) : the first strip from the
  crowded polymers with the allowance `8.47·10⁻³`.
-/

namespace YangMills.SeamPay

open YangMills.SurfaceGrowth YangMills.Surgery YangMills.Gluing YangMills.FatWindow

theorem five_step : (5 : ℚ) * (1 / 5) = 1 := by norm_num

/-- Three candidates at a pending link, each of weight `(1/5)(5/3)`. -/
theorem seam_step : (3 : ℚ) * (1 / 5 * (5 / 3)) = 1 := by norm_num

/-- The joining plaquette makes two seams at once. -/
theorem double_seam : (1 : ℚ) / 5 * (5 / 3) ^ 2 = 5 / 9 := by norm_num

/-- The potential with one pending link and `a` live candidates. -/
def phiS (a : ℕ) : ℚ := a / 3
/-- Two pending links, not joined. -/
def phiD (a b : ℕ) : ℚ := (min a b : ℕ) * (3 + 2 * (max a b : ℕ)) / 27
/-- Two joined pending links, with `p` and `q` live candidates besides the joining one. -/
def phiL (p q : ℕ) : ℚ := 5 / 9 + p * q / 9

theorem phi_le_one :
    (∀ a : Fin 4, phiS a ≤ 1) ∧ (∀ a b : Fin 4, phiD a b ≤ 1) ∧ (∀ p q : Fin 3, phiL p q ≤ 1) := by
  unfold phiS phiD phiL; decide +kernel

/-- No pending link: at most five steps of weight `1/5`, children with `Φ ≤ 1`. -/
theorem step_E : (5 : ℚ) * (1 / 5) * 1 ≤ 1 := by norm_num

/-- One pending link: `a` steps of weight `1/3`, children with `Φ ≤ 1`. -/
theorem step_S : ∀ a : Fin 4, ((a : ℕ) : ℚ) * (1 / 3) * 1 ≤ phiS a := by
  unfold phiS; decide +kernel

/-- Two pending links apart, `a ≤ b`: the children have `Φ ≤ b/3` or `Φ ≤ 5/9 + 2(b−1)/9`. -/
theorem step_D : ∀ a b : Fin 4, a ≤ b →
    ((a : ℕ) : ℚ) * (1 / 3) * max (max (phiS b) (phiD b 3)) (phiL ((b : ℕ) - 1) 2) ≤ phiD a b := by
  unfold phiS phiD phiL; decide +kernel

/-- Two joined pending links: the joining plaquette, and `p` other candidates. -/
theorem step_L : ∀ p q : Fin 3,
    (5 : ℚ) / 9 * 1 + ((p : ℕ) : ℚ) * (1 / 3) * max (phiS q) (phiD q 3) ≤ phiL p q := by
  unfold phiS phiD phiL; decide +kernel

/-- Theorem `app:surg:thm:seampay`: a surface through a link contains two of its six plaquettes. -/
theorem link_factor : (1 : ℚ) / 2 * 6 * (1 / 5) = 3 / 5 := by norm_num

/-- Counting the pairs of a plaquette and one of its links. -/
theorem links_of_surface (n σ L : ℕ) (hσ : σ ≤ L) (h : 4 * n = 2 * (L - σ) + 4 * σ) :
    L = 2 * n - σ := by omega

/-- `c₀ = (Ψ(1 + 1/200))⁻¹`. -/
def c0 : ℚ := 1 / (100 / 99 * (1 + 1 / 200))

theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

theorem five_x1_lt : 5 * x1 < 7892 / 10000 := by decide +kernel

theorem five_x1_pos : 0 ≤ 5 * x1 := by decide +kernel

theorem tail_mono (n : ℕ) (hn : 26 ≤ n) : (5 * x1) ^ n ≤ (5 * x1) ^ 26 :=
  pow_le_pow_of_le_one five_x1_pos (by linarith [five_x1_lt]) hn

/-- Corollary `app:surg:cor:allself`. -/
theorem all_self : bottom + 12 / 5 * c0 * (5 * x1) ^ 26 < 50068 / 10000000 := by
  decide +kernel

/-- The fat part is below the allowance of Theorem `app:surg:thm:glue`. -/
theorem fat_hyp : (50068 : ℚ) / 10000000 < 687 / 100000 := by norm_num

/-- Theorem `app:surg:thm:crowded`: the fixed point of the tree of pieces. -/
theorem strip_fixed : (1513 : ℚ) / 1000000 + 50068 / 10000000 < 3 / 200 := by norm_num

theorem strip_st : (1513 : ℚ) / 1000000 + 50068 / 10000000 = 65198 / 10000000 := by norm_num

/-- Theorem `app:surg:thm:crowded`: the budget `α/2` with the allowance `8.47·10⁻³`. -/
theorem strip_budget : (65198 : ℚ) / 10000000 + 15 / 10000000 + 847 / 100000 < 3 / 200 := by
  norm_num

end YangMills.SeamPay
