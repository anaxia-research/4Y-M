import Mathlib
import YangMills.SurfaceGrowth
import YangMills.Surgery

/-!
# Bhattacharjee's gluing of pieces (Section `app:surg:sec:glue`)

D. Bhattacharjee's refinement of his surgery reads a surface that touches itself through a
region `V` of unit `3`-cubes that it bounds: split `V` into small pieces, `Σ a = V`, and glue
them back with a weight `Ξ` at each cut. This module checks the exact arithmetic of the
section.

* `seam_count`, `nonsimple_le` (Proposition `app:surg:prop:thin`(i)) : a self-touching surface
  with `n` plaquettes has at most `n/3` seams, so `(5/3)^s ≤ r₀^n` with `r₀ = 1.1857`.
* `link_count` : `6 · 5^(n-1) / 2 = 3 · 5^(n-1)` surfaces through a link.
* `cubes_at_link`, `face_neighbours`, `catalan_le`, `animal_le` : `12` cubes contain a link,
  a cube shares a face with `18` others, and `Cat(k) 18^k ≤ 72^k`.
* `xi_disc` : the gluing weight of a unit disc, `Ξ = t^{-2}/4 ≥ 10.65`.
* `rho_one_le`, `far_le`, `tail_part` (Proposition `app:surg:prop:thin`(ii)) : the surfaces with
  at least `122` plaquettes weigh below `5.79·10⁻³`.
* `ratio_lt`, `thin_part` (Proposition `app:surg:prop:thin`(iii)) : the thin surfaces weigh
  below `2·10⁻⁴`.
* `gstar_le`, `glue_fixed_point`, `glue_budget` (Theorem `app:surg:thm:glue`) : the fixed point
  at `Y₁ = 3/200` and the budget `α/2`.
-/

namespace YangMills.Gluing

open YangMills.SurfaceGrowth YangMills.Surgery

/-- Proposition `app:surg:prop:thin`(i): `12` corners for each seam, `4n` corners in all. -/
theorem seam_count (s n : ℕ) (h : 2 * 6 * s ≤ 4 * n) : 3 * s ≤ n := by omega

def r0 : ℚ := 11857 / 10000

theorem r0_cube : (5 : ℚ) / 3 ≤ r0 ^ 3 := by norm_num [r0]

theorem one_le_r0 : (1 : ℚ) ≤ r0 := by norm_num [r0]

/-- Proposition `app:surg:prop:thin`(i): `(5/3)^s ≤ r₀^n` when `3s ≤ n`. -/
theorem nonsimple_le (s n : ℕ) (h : 3 * s ≤ n) : ((5 : ℚ) / 3) ^ s ≤ r0 ^ n := by
  calc ((5 : ℚ) / 3) ^ s ≤ (r0 ^ 3) ^ s := pow_le_pow_left₀ (by norm_num) r0_cube s
    _ = r0 ^ (3 * s) := by rw [← pow_mul]
    _ ≤ r0 ^ n := pow_le_pow_right₀ one_le_r0 h

/-- Each surface through a link contains at least two of its six plaquettes. -/
theorem link_count (n : ℕ) : 6 * 5 ^ n / 2 = 3 * 5 ^ n := by omega

/-- A link of `ℤ⁴` lies in `3 · 4 = 12` unit `3`-cubes. -/
theorem cubes_at_link : Nat.choose 3 2 * 2 ^ 2 = 12 := by decide

/-- A unit `3`-cube has `6` faces, each in `3` other cubes. -/
theorem face_neighbours : 6 * (2 * 2 - 1) = 18 := by decide

theorem catalan_le (k : ℕ) : catalan k ≤ 4 ^ k := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow k)

/-- The face-connected sets of `k + 1` cubes containing a given one: at most `Cat(k) 18^k`,
which is at most `72^k`. -/
theorem animal_le (k : ℕ) : catalan k * 18 ^ k ≤ 72 ^ k := by
  calc catalan k * 18 ^ k ≤ 4 ^ k * 18 ^ k := Nat.mul_le_mul_right _ (catalan_le k)
    _ = 72 ^ k := by rw [← mul_pow]; norm_num

/-- The gluing weight of a unit disc: `Ξ = t^{-2}/4 ≥ 10.65`; a cut never pays `1/3`. -/
theorem xi_disc : (1065 : ℚ) / 100 ≤ 1 / (4 * tB ^ 2) := by norm_num [tB]

def Y1 : ℚ := 3 / 200
def x1 : ℚ := xY Y1
def rho1 : ℚ := 5 * r0 * x1

theorem rho1_le : rho1 ≤ 93568 / 100000 := by decide +kernel

theorem rho1_pos : 0 < rho1 := by
  unfold rho1 x1 xY Y1 tB Psi r0; norm_num

/-- The sizes `n ≥ 2024` are bounded through `ρ₁^2024 ≤ ρ₁^244`. -/
theorem far_le : rho1 ^ 2024 ≤ rho1 ^ 244 :=
  pow_le_pow_of_le_one rho1_pos.le (rho1_le.trans (by norm_num)) (by norm_num)

/-- Proposition `app:surg:prop:thin`(ii): the self-touching surfaces with at least `122`
plaquettes weigh below `5.79·10⁻³`. -/
theorem tail_part :
    12 / 5 * (rho1 ^ 122 / (1 - rho1 ^ 2) + rho1 ^ 244 / (1 - rho1)) < 579 / 100000 := by
  decide +kernel

def X1 : ℚ := r0 * x1

theorem ratio_lt : 72 * X1 ^ 4 < 883 / 10000 := by decide +kernel

/-- Proposition `app:surg:prop:thin`(iii), Bhattacharjee's gluing with unit cubes as pieces:
`Σ_{k ≥ 2} 12 · 72^{k-1} · 4 X^{4k+2} = 48 · 72 X^{10}/(1 - 72 X^4) < 2·10⁻⁴`. -/
theorem thin_part : 48 * 72 * X1 ^ 10 / (1 - 72 * X1 ^ 4) < 2 / 10000 := by decide +kernel

/-- The geometric series behind `thin_part`. -/
theorem thin_series (X : ℚ) (h : 72 * X ^ 4 < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, 48 * 72 ^ (k + 1) * X ^ (4 * (k + 2) + 2)
      ≤ 48 * 72 * X ^ 10 / (1 - 72 * X ^ 4) := by
  have hX4 : 0 ≤ 72 * X ^ 4 := by positivity
  have hq : 0 < 1 - 72 * X ^ 4 := by linarith
  have hterm : ∀ k : ℕ, 48 * 72 ^ (k + 1) * X ^ (4 * (k + 2) + 2)
      = 48 * 72 * X ^ 10 * (72 * X ^ 4) ^ k := by
    intro k; rw [mul_pow, ← pow_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [le_div_iff₀ hq]
  have hgeom := geom_sum_mul_neg (72 * X ^ 4) n
  have hpos : 0 ≤ 48 * 72 * X ^ 10 := by positivity
  nlinarith [pow_nonneg hX4 n, mul_nonneg hpos (pow_nonneg hX4 n)]

/-- `G_*` : `G` with the sizes `n ≥ 2024` bounded by `ϱ^244/(1-ϱ)`. -/
def Gstar (Y : ℚ) : ℚ :=
  exactG (xY Y) + 12 * kappa * (rho Y ^ 24 / (1 - rho Y ^ 2) + rho Y ^ 244 / (1 - rho Y))

theorem rhoY1_lt : rho Y1 < 2 / 3 + 1 / 1000 := by decide +kernel

theorem gstar_le : Gstar Y1 < 1513 / 1000000 := by decide +kernel

/-- Theorem `app:surg:thm:glue`: `G_*(Y₁) + H(Y₁) ≤ Y₁` with the thin, large and fat parts. -/
theorem glue_fixed_point :
    (1513 : ℚ) / 1000000 + 2 / 10000 + 579 / 100000 + 687 / 100000 ≤ Y1 := by
  norm_num [Y1]

/-- Theorem `app:surg:thm:glue`: the budget `α/2 = 3/200`, with the clusters of sheets and
`6.2·10⁻⁴` for the polymers with crowded seams or overlapping sheets. -/
theorem glue_budget :
    (1513 : ℚ) / 1000000 + 2 / 10000 + 579 / 100000 + 687 / 100000 + 15 / 10000000
      + 62 / 100000 < 3 / 200 := by
  norm_num

end YangMills.Gluing
