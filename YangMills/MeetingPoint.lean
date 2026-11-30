import Mathlib
import YangMills.ThreeSheets

/-!
# One meeting point (Section `app:surg:sec:meet`)

Bhattacharjee's cut and reading of the vertices through the corner graphs, carried to a polymer
in which two seams meet at a single site. This module checks the exact arithmetic of the section.

* `corner_edges`, `corner_cycles`, `seam_component` (Lemma `app:surg:lem:meet`) : the graph of
  the eight links at a site has `24` edges and a cycle space of dimension `17`, and two components
  with five nodes each do not fit in eight nodes.
* `smallest_crowded` (Lemma `app:surg:lem:meet`) : `24 · 4 = 96` graphs with seven edges.
* `cat_two`, `cat_three` (Lemma `app:surg:lem:local`) : `c(m) (2m-1)!!` is `2` and `5`.
* `root_factor`, `wrap_factor` (Theorem `app:surg:thm:onemeet`) : `(1/4) · 2n · 4 = 2n` and
  `4 · 2 · 2024 = 16192`.
* `tail_step`, `tail_mono` : `2n (5x)^n` decreases from `n = 24` on.
* `onemeet_bound` (Theorem `app:surg:thm:onemeet`) : `(48 (5x)^24 + 16192 (5x)^244) S ≤ 2.9185e-3`
  at `S = 0.022715`, with `(5x)^2024 ≤ (5x)^244`.
* `meet_budget` (Corollary `app:surg:cor:meet`) : `2.9185e-3 + 5.56e-3 ≤ 8.48e-3`, and the full
  budget stays below `3/200`.
-/

namespace YangMills.MeetingPoint

open YangMills.SurfaceGrowth YangMills.Surgery YangMills.ThreeSheets

/-! ### Corner graphs -/

/-- The eight links at a site, two joined unless opposite: `28 - 4 = 24` edges. -/
theorem corner_edges : Nat.choose 8 2 - 4 = 24 := by decide

/-- The even subgraphs form a space of dimension `24 - 8 + 1 = 17`. -/
theorem corner_cycles : 24 - 8 + 1 = 17 ∧ 2 ^ 17 = 131072 := by norm_num

/-- A component with a node of degree at least `4` has at least `5` nodes; two such components
need more than the `8` links at a site. -/
theorem seam_component : 8 < 5 + 5 := by norm_num

/-- The graphs with seven edges: an ordered edge `u v` and three of the four common neighbours. -/
theorem smallest_crowded : 24 * Nat.choose 4 3 = 96 := by decide

/-! ### Local factor -/

/-- `Cat(2) = c(2) · 3 = 2`. -/
theorem cat_two : cm 2 * 3 = 2 := by
  unfold cm; norm_num [Nat.factorial]

/-- `Cat(3) = c(3) · 15 = 5`. -/
theorem cat_three : cm 3 * 15 = 5 := by
  unfold cm; norm_num [Nat.factorial]

/-- The seven-edge graphs: the bound `4 J* = 28/3` is attained. -/
theorem seven_edge_value : (4 : ℚ) * (7 / 3) = 28 / 3 := by norm_num

/-! ### Rooting and the tail -/

/-- Rooting at a meeting point: `(1/4) · 2n · 4 = 2n`. -/
theorem root_factor (n : ℚ) : 1 / 4 * (2 * n) * 4 = 2 * n := by ring

/-- The supports that wrap the torus: `4 · 2 · 2024 = 16192`. -/
theorem wrap_factor : 4 * 2 * 2024 = 16192 := by norm_num

/-- The ratio `5x` at the end of the first strip. -/
def y5 : ℚ := 5 * (tB * Psi ^ 2)

theorem y5_pos : 0 ≤ y5 := by unfold y5 tB Psi; norm_num

theorem y5_decay : 25 / 24 * y5 ≤ 1 := by unfold y5 tB Psi; norm_num

theorem y5_le_one : y5 ≤ 1 := by unfold y5 tB Psi; norm_num

/-- One step of the tail: `2(k+1) z^(k+1) ≤ 2k z^k` once `k ≥ 24` and `(25/24) z ≤ 1`. -/
theorem tail_step (z : ℚ) (h0 : 0 ≤ z) (h1 : 25 / 24 * z ≤ 1) (k : ℕ) (hk : 24 ≤ k) :
    2 * ((k : ℚ) + 1) * z ^ (k + 1) ≤ 2 * (k : ℚ) * z ^ k := by
  have hk' : (24 : ℚ) ≤ k := by exact_mod_cast hk
  have hz : 0 ≤ z ^ k := pow_nonneg h0 k
  have hkz : ((k : ℚ) + 1) * z ≤ k := by nlinarith
  calc 2 * ((k : ℚ) + 1) * z ^ (k + 1) = 2 * z ^ k * (((k : ℚ) + 1) * z) := by ring
    _ ≤ 2 * z ^ k * k := by
        apply mul_le_mul_of_nonneg_left hkz
        positivity
    _ = 2 * (k : ℚ) * z ^ k := by ring

/-- `2n z^n ≤ 48 z^24` for every `n ≥ 24`. -/
theorem tail_mono (z : ℚ) (h0 : 0 ≤ z) (h1 : 25 / 24 * z ≤ 1) :
    ∀ n : ℕ, 24 ≤ n → 2 * (n : ℚ) * z ^ n ≤ 48 * z ^ 24 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have := tail_step z h0 h1 k hk
    push_cast
    linarith

/-- The far supports: `z^2024 ≤ z^244` for `0 ≤ z ≤ 1`. -/
theorem far_pow' (z : ℚ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : z ^ 2024 ≤ z ^ 244 :=
  pow_le_pow_of_le_one h0 h1 (by norm_num)

/-- Theorem `app:surg:thm:onemeet`: the bound at `S* ≤ 0.022715`. -/
theorem onemeet_bound :
    (48 * y5 ^ 24 + 16192 * y5 ^ 244) * (22715 / 1000000) ≤ 29185 / 10000000 := by
  unfold y5 tB Psi; norm_num

/-- With the far term at `2024`, by `far_pow'`. -/
theorem onemeet_bound_2024 (S : ℚ) (hS : S ≤ 22715 / 1000000) :
    (48 * y5 ^ 24 + 16192 * y5 ^ 2024) * S ≤ 29185 / 10000000 := by
  have hf := far_pow' y5 y5_pos y5_le_one
  have h24 : 0 ≤ y5 ^ 24 := pow_nonneg y5_pos 24
  have h2024 : 0 ≤ y5 ^ 2024 := pow_nonneg y5_pos 2024
  have hA : 0 ≤ 48 * y5 ^ 24 + 16192 * y5 ^ 2024 := by positivity
  calc (48 * y5 ^ 24 + 16192 * y5 ^ 2024) * S
      ≤ (48 * y5 ^ 24 + 16192 * y5 ^ 2024) * (22715 / 1000000) :=
        mul_le_mul_of_nonneg_left hS hA
    _ ≤ (48 * y5 ^ 24 + 16192 * y5 ^ 244) * (22715 / 1000000) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        linarith
    _ ≤ 29185 / 10000000 := onemeet_bound

/-! ### Budget -/

/-- Corollary `app:surg:cor:meet`: the one-meeting-point part and the rest fit in `8.48e-3`. -/
theorem meet_budget : (29185 : ℚ) / 10000000 + 556 / 100000 ≤ 848 / 100000 := by norm_num

/-- The whole budget at the end of the first strip. -/
theorem meet_total :
    (65199 : ℚ) / 10000000 + 38631 / 10 ^ 13 + 29185 / 10000000 + 556 / 100000 < 3 / 200 := by
  norm_num

end YangMills.MeetingPoint
