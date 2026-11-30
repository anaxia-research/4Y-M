import Mathlib
import YangMills.CentreTwists

/-!
# Closed surfaces at the end of the first strip (Section `ly:sec:surfaces`)

A *surface* is a closed polymer in which every link lies in exactly two plaquettes. At a site
the corners of a surface form a subgraph of `K_{2,2,2,2}` with all degrees in `{0, 2}`; each
cycle is one vertex of the glued surface. For a set `H` of corners,
`S_H(y, z) = Σ_{Γ ⊇ H} y^{|Γ| - |H|} z^{cyc Γ}` is a polynomial with nonnegative integer
coefficients; the terms `(a, c, k)` below stand for `k y^a z^c`.

* `vertex_ineq` (Lemma `ly:lem:vertex`(i)): the `91` distinct polynomials of the sets `H` with
  a node of degree `2` are at most `0.99372` at `y = 57/200`, `z = 83/100`.
* `root_value`, `kappa_mu` (Lemma `ly:lem:vertex`(ii),(iii)): the root value `Q`, and
  `κ = yQ/z² < 0.5826`, `μ = 1/(yz) < 4.2275`.
* `count_of_weight`: the Euler step `z^V ≥ z^{n+2}` for `V ≤ n + 2`.
* `exp_alpha_d_le`, `surface_sum`, `budget` (Proposition `ly:prop:surfgas`): with rational
  upper bounds for the activities `a_j(0.600203)` (`d_j ≤ 12`), for the terms `d_j ≥ 13`, and
  for `e^{α+d}`, the exact part (sizes `≤ 22`) plus the tail (sizes `≥ 24`) is at most
  `9.79·10⁻⁴`, and `α/2 - 9.79·10⁻⁴ > 0.014`.
* `x2024` (Lemma `ly:lem:KPstep`): `6 · 4048³ · 2025 · e^{-105248/2500} < 4.2·10⁻⁴`.
-/

namespace YangMills.SurfaceGrowth

/-- Evaluate `Σ k y^a z^c` over the terms `(a, c, k)`. -/
def evalPoly (P : List (ℕ × ℕ × ℕ)) (y z : ℚ) : ℚ :=
  (P.map fun t => (t.2.2 : ℚ) * y ^ t.1 * z ^ t.2.1).sum

def yv : ℚ := 57 / 200
def zv : ℚ := 83 / 100

def vertexPolys : List (List (ℕ × ℕ × ℕ)) := [
  [(0, 1, 1)],
  [(0, 1, 1), (3, 2, 1)],
  [(0, 1, 1), (3, 2, 2), (4, 2, 1)],
  [(0, 1, 1), (3, 2, 4), (4, 2, 3)],
  [(0, 1, 1), (3, 2, 7), (4, 2, 9), (5, 2, 6)],
  [(0, 1, 1), (4, 2, 1)],
  [(0, 2, 1)],
  [(1, 1, 1)],
  [(1, 1, 1), (2, 1, 1)],
  [(1, 1, 1), (2, 1, 1), (3, 1, 1)],
  [(1, 1, 1), (2, 1, 1), (3, 1, 3), (4, 1, 3), (4, 2, 1)],
  [(1, 1, 1), (2, 1, 2)],
  [(1, 1, 1), (2, 1, 2), (3, 1, 2)],
  [(1, 1, 1), (2, 1, 2), (3, 1, 2), (4, 1, 2)],
  [(1, 1, 1), (2, 1, 2), (3, 1, 4), (4, 1, 4), (4, 2, 1)],
  [(1, 1, 1), (2, 1, 2), (3, 1, 7), (4, 1, 14), (4, 2, 4), (5, 1, 14), (5, 2, 5)],
  [(1, 1, 1), (2, 1, 3), (3, 1, 4), (4, 1, 2)],
  [(1, 1, 1), (2, 1, 3), (3, 1, 7), (4, 1, 12), (4, 2, 2), (5, 1, 10), (5, 2, 3)],
  [(1, 1, 1), (2, 1, 3), (3, 1, 11), (4, 1, 31), (4, 2, 7), (5, 1, 56), (5, 2, 19), (6, 1, 50), (6, 2, 21)],
  [(1, 1, 1), (2, 1, 4), (3, 1, 8), (4, 1, 8), (5, 1, 8), (5, 2, 1)],
  [(1, 1, 1), (3, 1, 1)],
  [(1, 2, 1)],
  [(1, 2, 1), (2, 2, 1)],
  [(1, 2, 1), (2, 2, 1), (3, 2, 1)],
  [(1, 2, 1), (2, 2, 2)],
  [(1, 2, 1), (2, 2, 2), (3, 2, 2)],
  [(2, 1, 1)],
  [(2, 1, 1), (2, 2, 1)],
  [(2, 1, 1), (2, 2, 1), (3, 1, 2), (3, 2, 1)],
  [(2, 1, 1), (2, 2, 1), (3, 1, 2), (3, 2, 2)],
  [(2, 1, 1), (2, 2, 1), (3, 1, 3), (3, 2, 2)],
  [(2, 1, 1), (2, 2, 1), (3, 1, 4), (3, 2, 2), (4, 1, 5), (4, 2, 3)],
  [(2, 1, 1), (2, 2, 1), (3, 1, 4), (3, 2, 4), (4, 1, 4), (4, 2, 2)],
  [(2, 1, 1), (2, 2, 1), (3, 1, 4), (3, 2, 4), (4, 1, 8), (4, 2, 6)],
  [(2, 1, 1), (2, 2, 1), (3, 1, 5), (3, 2, 3), (4, 1, 7), (4, 2, 4)],
  [(2, 1, 1), (2, 2, 1), (3, 1, 6), (3, 2, 4), (4, 1, 4), (4, 2, 2)],
  [(2, 1, 1), (3, 1, 2)],
  [(2, 1, 1), (3, 1, 2), (3, 2, 1)],
  [(2, 1, 1), (3, 1, 3), (3, 2, 1)],
  [(2, 1, 1), (3, 1, 4), (3, 2, 2), (4, 1, 8), (4, 2, 4)],
  [(2, 1, 1), (3, 1, 5), (3, 2, 1), (4, 1, 7), (4, 2, 2)],
  [(2, 1, 1), (3, 1, 5), (3, 2, 2), (4, 1, 7), (4, 2, 3)],
  [(2, 1, 1), (3, 1, 6), (3, 2, 2), (4, 1, 4), (4, 2, 2)],
  [(2, 1, 1), (3, 1, 6), (3, 2, 3), (4, 1, 20), (4, 2, 10), (5, 1, 20), (5, 2, 10)],
  [(2, 1, 1), (3, 1, 7), (3, 2, 2), (4, 1, 19), (4, 2, 7), (5, 1, 25), (5, 2, 11)],
  [(2, 1, 1), (3, 1, 8), (3, 2, 3), (4, 1, 18), (4, 2, 8), (5, 1, 18), (5, 2, 8)],
  [(2, 1, 2)],
  [(2, 1, 2), (2, 2, 1)],
  [(2, 1, 2), (2, 2, 1), (3, 1, 2), (3, 2, 1)],
  [(2, 1, 2), (2, 2, 1), (3, 1, 4), (3, 2, 2), (4, 1, 6), (4, 2, 3)],
  [(2, 1, 2), (3, 1, 2)],
  [(2, 1, 2), (3, 1, 2), (3, 2, 1)],
  [(2, 1, 2), (3, 1, 4)],
  [(2, 1, 2), (3, 1, 4), (3, 2, 1)],
  [(2, 1, 2), (3, 1, 4), (3, 2, 1), (4, 1, 6), (4, 2, 2)],
  [(2, 1, 2), (3, 1, 4), (3, 2, 2), (4, 1, 6), (4, 2, 2)],
  [(2, 1, 2), (3, 1, 4), (4, 1, 6), (4, 2, 1)],
  [(2, 1, 2), (3, 1, 6), (3, 2, 2), (4, 1, 8), (4, 2, 3)],
  [(2, 1, 2), (3, 1, 6), (3, 2, 2), (4, 1, 18), (4, 2, 6), (5, 1, 22), (5, 2, 10)],
  [(2, 1, 2), (3, 1, 6), (4, 1, 8), (4, 2, 1)],
  [(2, 1, 2), (3, 1, 8), (4, 1, 4), (4, 2, 2)],
  [(2, 1, 2), (3, 1, 8), (4, 1, 12), (4, 2, 2)],
  [(2, 1, 2), (3, 1, 8), (4, 1, 22), (4, 2, 2), (5, 1, 28), (5, 2, 7)],
  [(2, 1, 2), (3, 1, 10), (4, 1, 20), (4, 2, 4), (5, 1, 20), (5, 2, 6)],
  [(2, 1, 3), (3, 1, 4), (4, 1, 2)],
  [(2, 1, 3), (3, 1, 6), (4, 1, 6)],
  [(2, 1, 4), (3, 1, 10), (4, 1, 16), (5, 1, 12), (5, 2, 2)],
  [(2, 1, 5), (3, 1, 16), (4, 1, 36), (5, 1, 56), (5, 2, 8), (6, 1, 48), (6, 2, 13)],
  [(2, 2, 1)],
  [(2, 2, 1), (3, 2, 1)],
  [(2, 2, 1), (3, 2, 3)],
  [(2, 2, 2)],
  [(2, 2, 2), (3, 2, 2)],
  [(2, 2, 2), (3, 2, 4), (4, 2, 4)],
  [(2, 2, 3), (3, 2, 4), (4, 2, 2)],
  [(3, 1, 4), (3, 2, 1)],
  [(3, 1, 4), (3, 2, 1), (4, 1, 15), (4, 2, 6)],
  [(3, 1, 4), (3, 2, 2)],
  [(3, 1, 4), (3, 2, 2), (4, 1, 12), (4, 2, 6)],
  [(3, 1, 4), (3, 2, 4)],
  [(3, 1, 4), (4, 1, 16), (4, 2, 5)],
  [(3, 1, 5), (3, 2, 1)],
  [(3, 1, 5), (3, 2, 1), (4, 1, 12), (4, 2, 6)],
  [(3, 1, 5), (3, 2, 2)],
  [(3, 1, 5), (3, 2, 2), (4, 1, 12), (4, 2, 5)],
  [(3, 1, 5), (3, 2, 3)],
  [(3, 1, 6)],
  [(3, 1, 6), (3, 2, 2)],
  [(3, 1, 6), (4, 1, 14), (4, 2, 3)],
  [(3, 1, 8)],
  [(3, 2, 1)]]

def rootPoly : List (ℕ × ℕ × ℕ) := [(2, 1, 4), (3, 1, 17), (4, 1, 60), (5, 1, 160), (5, 2, 28), (6, 1, 280), (6, 2, 84), (7, 1, 248), (7, 2, 97)]

theorem vertex_polys_length : vertexPolys.length = 91 := by decide

/-- Lemma `ly:lem:vertex`(i). -/
theorem vertex_ineq : ∀ P ∈ vertexPolys, evalPoly P yv zv ≤ 99372 / 100000 := by
  decide +kernel

def Qroot : ℚ := 180226583981738733969 / 128000000000000000000

/-- Lemma `ly:lem:vertex`(ii): the value at a single corner. -/
theorem root_value : evalPoly rootPoly yv zv = Qroot := by decide +kernel

def kappa : ℚ := yv * Qroot / zv ^ 2
def mu : ℚ := 1 / (yv * zv)

/-- Lemma `ly:lem:vertex`(iii): the constants of the count. -/
theorem kappa_mu : kappa < 5826 / 10000 ∧ mu < 42275 / 10000 := by decide +kernel

/-- The Euler step: if every surface has at most `n + 2` vertices, the weighted sum
`Σ y^n z^V` is at least the count times `y^n z^{n+2}`. -/
theorem count_of_weight {y z : ℝ} (n : ℕ) (Vs : List ℕ) (hy : 0 ≤ y) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (hV : ∀ v ∈ Vs, v ≤ n + 2) :
    (Vs.length : ℝ) * (y ^ n * z ^ (n + 2)) ≤ (Vs.map fun v => y ^ n * z ^ v).sum := by
  induction Vs with
  | nil => simp
  | cons v Vs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_succ]
    have hv : v ≤ n + 2 := hV v (by simp)
    have h1 : z ^ (n + 2) ≤ z ^ v := pow_le_pow_of_le_one hz0 hz1 hv
    have h2 := ih (fun w hw => hV w (by simp [hw]))
    have h3 : y ^ n * z ^ (n + 2) ≤ y ^ n * z ^ v :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hy n)
    linarith

def Ehi : ℚ := 1035826853455159 / 1000000000000000
def r13 : ℚ := 1 / 1000000000000000
def ahi : List (ℕ × ℚ) := [(2, 73923993645551 / 500000000000000), (3, 917507372047 / 62500000000000), (4, 548229348713 / 500000000000000), (5, 65613227849 / 1000000000000000), (6, 1637380259 / 500000000000000), (7, 140169221 / 1000000000000000), (8, 2625781 / 500000000000000), (9, 174937 / 1000000000000000), (10, 2623 / 500000000000000), (11, 9 / 62500000000000), (12, 1 / 250000000000000)]
def qbs : List (ℕ × ℚ) := [(2, 81 / 125), (3, 13 / 200), (4, 1 / 200), (5, 1 / 1000), (6, 1 / 1000), (7, 1 / 1000), (8, 1 / 1000), (9, 1 / 1000), (10, 1 / 1000), (11, 1 / 1000), (12, 1 / 1000), (13, 1 / 1000)]

/-- `e^{α+d} ≤ Ehi` for `α = 3/100`, `d = 13/2500`, from the Taylor bound of order `8`. -/
theorem exp_alpha_d_le : Real.exp (3 / 100 + 13 / 2500) ≤ (Ehi : ℝ) := by
  have hx : |(3 / 100 + 13 / 2500 : ℝ)| ≤ 1 := by norm_num [abs_of_nonneg]
  have h := Real.exp_bound hx (n := 8) (by norm_num)
  have h' := (abs_sub_le_iff.mp h).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h'
  norm_num [abs_of_nonneg] at h'
  norm_num [Ehi]
  linarith

def counts : List (ℕ × ℕ) :=
  [(6, 4), (10, 60), (12, 80), (14, 1092), (16, 2728), (18, 23508), (20, 80480), (22, 551408)]

/-- `Σ_j d_j² a_j^n`, with the terms `d_j ≥ 13` bounded by `2 · 13² · r13^n`. -/
def Zn (n : ℕ) : ℚ := (ahi.map fun t => ((t.1 : ℚ) ^ 2) * t.2 ^ n).sum + 338 * r13 ^ n

def exactPart : ℚ := (counts.map fun t => 3 * (t.2 : ℚ) * Zn t.1 * Ehi ^ t.1).sum

def qOf (a : ℚ) : ℚ := mu * a * Ehi

/-- Even sizes `24 ≤ n < 2024` (ratio `q²`) and all sizes `n ≥ 2024` (ratio `qb ≥ q`). -/
def tailTerm (w a qb : ℚ) : ℚ :=
  3 * kappa * w * (qOf a ^ 24 / (1 - qOf a ^ 2) + qb ^ 2024 / (1 - qb))

def tailPart : ℚ :=
  ((ahi.zip qbs).map fun t => tailTerm ((t.1.1 : ℚ) ^ 2) t.1.2 t.2.2).sum
    + tailTerm 338 r13 ((qbs.getLast?).getD (0, 0)).2

theorem qb_ok : ∀ t ∈ ahi.zip qbs, t.1.1 = t.2.1 ∧ qOf t.1.2 ≤ t.2.2 ∧ t.2.2 < 1 := by
  decide +kernel

theorem qb13_ok : ((qbs.getLast?).getD (0, 0)).1 = 13 ∧
    qOf r13 ≤ ((qbs.getLast?).getD (0, 0)).2 ∧ ((qbs.getLast?).getD (0, 0)).2 < 1 := by
  decide +kernel

/-- Proposition `ly:prop:surfgas`: the surface sum at `b = 0.600203` is below `9.79·10⁻⁴`. -/
theorem surface_sum : exactPart + tailPart ≤ 979 / 1000000 := by decide +kernel

/-- What is left of the budget `α/2` for the closed polymers that are not surfaces. -/
theorem budget : (3 / 100 : ℚ) / 2 - 979 / 1000000 > 14 / 1000 := by norm_num

/-- Lemma `ly:lem:KPstep`: `6 L³ (M+1) e^{-4dM} < 4.2·10⁻⁴` at `L = 4048`, `M = 2024`,
`d = 13/2500`. -/
theorem x2024 : 6 * (4048 : ℝ) ^ 3 * 2025 * Real.exp (-(105248 / 2500)) < 42 / 100000 := by
  have ht := YangMills.CentreTwists.exp_ge_taylor (105248 / 160000) (by norm_num)
  have hc : (193053 / 100000 : ℝ) ≤ YangMills.CentreTwists.taylor7 (105248 / 160000) := by
    unfold YangMills.CentreTwists.taylor7; norm_num
  have hpow : Real.exp (105248 / 2500) = Real.exp (105248 / 160000) ^ 64 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hc64 : (193053 / 100000 : ℝ) ^ 64 ≤ Real.exp (105248 / 2500) := by
    rw [hpow]; exact pow_le_pow_left₀ (by norm_num) (hc.trans ht) 64
  have hpos : 0 < Real.exp (105248 / 2500) := Real.exp_pos _
  have hkey : 6 * (4048 : ℝ) ^ 3 * 2025 < 42 / 100000 * (193053 / 100000 : ℝ) ^ 64 := by norm_num
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]
  nlinarith

end YangMills.SurfaceGrowth
