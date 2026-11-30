import Mathlib
import YangMills.CentreTwists
import YangMills.SurfaceGrowth

/-!
# Dense sites, seams and the second rung (Section `ly:sec:dense`)

The star of a site is the set of the `24` plaquettes with a corner there; a site is dense in a
polymer when its whole star belongs to the polymer. `c_□ = Σ_j d_j² a_j^6` is the activity of
the boundary of a unit `3`-cube.

* `star_overlap` (Proposition `ly:prop:densecores`(i)): two distinct stars meet exactly for the
  `32` sites at offsets with one or two nonzero coordinates in `{-1, 1}`; the `8` neighbours share
  `6` plaquettes, the `24` diagonal sites share `1`.
* `triangle_partitions` (Lemma `ly:lem:dense`(ii)): the `24` pairs of signed unit vectors on
  different axes have exactly `8` partitions into triangles.
* `partial_star_min`, `near_dense_supports`, `seven_cubes` (Lemma `ly:lem:neardense`): with
  `m = 23, 22, 21` star plaquettes the bound `2m + s/2` is at least `47, 45, 42`; the `64` minimal
  supports with `21` star plaquettes; `64 c_□⁷ < 1.5·10⁻²⁹`.
* `seam_matchings` (Lemma `ly:lem:threecubes`): the six signed directions orthogonal to a link
  have exactly `8` perfect matchings with no opposite pair.
* `cbox_lt`, `minimal_dense`, `three_cubes` (Lemmas `ly:lem:dense`(iii), `ly:lem:threecubes`):
  `c_□ < 4.1788·10⁻⁵` at `b = 0.600203`, `8 c_□⁸ < 7.5·10⁻³⁵`, `8 c_□³ < 5.9·10⁻¹³`.
* `core_sum`, `core_ratio`, `core_bound` (Proposition `ly:prop:densecores`(iv)): the geometric sum
  `Σ_k 4·128^{k-1} W^k t^{6k+18} = 4 W t^{24} / (1 - 128 W t^6)`, and at `t = a_{1/2}(0.600203)`,
  `W = 200`: `128 W t^6 < 0.268` and the sum is below `1.3·10⁻¹⁷`.
* `x4048` (Lemma `ly:lem:KPstep2`): `6 · 8096³ · 4049 · e^{-210496/2500} < 3.5·10⁻²¹`.
* `second_strip` (Lemma `ly:lem:KPstep2`): `4.2·10⁻⁴ + 3.5·10⁻²¹ < 4.3·10⁻⁴ < 2·10⁻³`.
-/

namespace YangMills.DenseSites

open YangMills.SurfaceGrowth

/-! ## Stars -/

/-- A plaquette: base corner (coordinates shifted by `3`) and two axes `i < j`. -/
abbrev Plaq := (Fin 4 → ℕ) × Fin 4 × Fin 4

/-- The `24` plaquettes with a corner at `v` (coordinates of `v` at least `1`). -/
def star (v : Fin 4 → ℕ) : List Plaq :=
  ((List.finRange 4).flatMap fun i => (List.finRange 4).flatMap fun j =>
    if i < j then
      [(0, 0), (1, 0), (0, 1), (1, 1)].map fun (s, t) =>
        ((fun k => if k = i then v k - s else if k = j then v k - t else v k), i, j)
    else [])

/-- Offsets in `{-1,0,1}⁴`, encoded as `0, 1, 2` and added to the base point `(1,1,1,1)`. -/
def offsets : List (Fin 4 → ℕ) :=
  (List.range 81).map fun n => fun k => 1 + (n / 3 ^ (k : ℕ)) % 3

def common (w : Fin 4 → ℕ) : ℕ :=
  ((star (fun _ => 2)).filter fun p => (star w).contains p).length

theorem star_card : (star (fun _ => 2)).length = 24 := by decide

theorem star_overlap :
    ((offsets.filter fun w => w ≠ (fun _ => 2) ∧ common w ≠ 0).length = 32) ∧
    ((offsets.filter fun w => w ≠ (fun _ => 2) ∧ common w = 6).length = 8) ∧
    ((offsets.filter fun w => w ≠ (fun _ => 2) ∧ common w = 1).length = 24) := by
  decide +kernel

/-! ## Triangle partitions at a dense site -/

/-- Signed unit vectors `0, …, 7`; vector `v` lies on axis `v / 2`. -/
def pairs : List (ℕ × ℕ) :=
  ((List.range 8).flatMap fun a => (List.range 8).filterMap fun b =>
    if a < b ∧ a / 2 ≠ b / 2 then some (a, b) else none)

def pairIdx (a b : ℕ) : ℕ := (pairs.findIdx? (· = (min a b, max a b))).getD 0

/-- The `32` triangles, as bitmasks over the `24` pairs. -/
def triangles : List ℕ :=
  ((List.range 8).flatMap fun a => (List.range 8).flatMap fun b => (List.range 8).filterMap fun c =>
    if a < b ∧ b < c ∧ a / 2 ≠ b / 2 ∧ a / 2 ≠ c / 2 ∧ b / 2 ≠ c / 2 then
      some (2 ^ pairIdx a b + 2 ^ pairIdx a c + 2 ^ pairIdx b c) else none)

/-- The lowest set bit of a nonzero mask. -/
def lowBit (m : ℕ) : ℕ := m - (m &&& (m - 1))

/-- Number of partitions of the mask `m` into triangles (`fuel` bounds the depth). -/
def partitions : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | fuel + 1, m =>
    if m = 0 then 1 else
      (triangles.filter fun t => t &&& lowBit m ≠ 0 ∧ t &&& m = t).foldl
        (fun acc t => acc + partitions fuel (m - t)) 0

theorem pairs_card : pairs.length = 24 := by decide
theorem triangles_card : triangles.length = 32 := by decide +kernel

theorem triangle_partitions : partitions 8 (2 ^ 24 - 1) = 8 := by decide +kernel

/-! ## Partial stars -/

/-- Twice `2m + s/2` for the star with the pairs `miss` removed: `4m + s`. -/
def partialVal (miss : List (ℕ × ℕ)) : ℕ :=
  let deg := fun v => 6 - (miss.filter fun p => p.1 = v ∨ p.2 = v).length
  4 * (24 - miss.length) + ((List.range 8).filter fun v => deg v % 2 = 1).length

/-- Lemma `ly:lem:neardense`(i): with one, two or three pairs missing, `2m + s/2` is at least
`47`, `45` and `42`, and these values occur. -/
theorem partial_star_min :
    ((pairs.sublistsLen 1).all fun l => 94 ≤ partialVal l) ∧
    ((pairs.sublistsLen 2).all fun l => 90 ≤ partialVal l) ∧
    ((pairs.sublistsLen 3).all fun l => 84 ≤ partialVal l) ∧
    partialVal [(0, 2)] = 94 ∧ partialVal [(0, 2), (0, 4)] = 90 ∧
    partialVal [(0, 2), (0, 4), (2, 4)] = 84 := by
  set_option maxRecDepth 100000 in decide +kernel

/-- Lemma `ly:lem:neardense`(ii): removing one triangle from a full partition, the remaining `21`
pairs have `64` partitions into triangles in all. -/
theorem near_dense_supports :
    (triangles.map fun t => partitions 8 (2 ^ 24 - 1 - t)).sum = 64 := by decide +kernel

/-! ## Three cubes on one link -/

/-- Perfect matchings of the six transverse directions `0, …, 5` (opposite: `2k, 2k+1`) with no
opposite pair: count by choosing the partner of the least remaining direction. -/
def matchings : ℕ → List ℕ → ℕ
  | 0, l => if l = [] then 1 else 0
  | fuel + 1, l =>
    match l with
    | [] => 1
    | a :: rest =>
      (rest.filter fun b => a / 2 ≠ b / 2).foldl
        (fun acc b => acc + matchings fuel (rest.erase b)) 0

theorem seam_matchings : matchings 3 [0, 1, 2, 3, 4, 5] = 8 := by decide

theorem seam_inclusion_exclusion : (15 : ℤ) - 3 * 3 + 3 * 1 - 1 = 8 := by norm_num

/-! ## Activities of the dense sectors at `b = 0.600203` -/

/-- `c_□ = Σ_j d_j² a_j^6 ≤ Zn 6`, with the rational enclosures of `SurfaceGrowth`. -/
theorem cbox_lt : Zn 6 < 41788 / 1000000000 := by decide +kernel

theorem minimal_dense : 8 * Zn 6 ^ 8 < 75 / 10 ^ 36 := by decide +kernel

theorem three_cubes : 8 * Zn 6 ^ 3 < 59 / 10 ^ 14 := by decide +kernel

theorem seven_cubes : 64 * Zn 6 ^ 7 < 15 / 10 ^ 30 := by decide +kernel

/-- The rational upper bound for `a_{1/2}(0.600203)`. -/
def thi : ℚ := 73923993645551 / 500000000000000

theorem thi_eq : (ahi.head?.map Prod.snd) = some thi := by decide +kernel

theorem core_ratio : 128 * 200 * thi ^ 6 < 268 / 1000 := by decide +kernel

theorem core_bound : 4 * 200 * thi ^ 24 / (1 - 128 * 200 * thi ^ 6) < 13 / 10 ^ 18 := by
  decide +kernel

/-- Proposition `ly:prop:densecores`(iv): the geometric sum over the core sizes. -/
theorem core_sum (W t : ℝ) (hW : 0 ≤ W) (h : 128 * W * t ^ 6 < 1) :
    HasSum (fun k : ℕ => 4 * 128 ^ k * W ^ (k + 1) * t ^ (6 * (k + 1) + 18))
      (4 * W * t ^ 24 / (1 - 128 * W * t ^ 6)) := by
  have h0 : 0 ≤ 128 * W * t ^ 6 := by positivity
  have hg := (hasSum_geometric_of_lt_one h0 h).mul_left (4 * W * t ^ 24)
  have hf : (fun k : ℕ => 4 * 128 ^ k * W ^ (k + 1) * t ^ (6 * (k + 1) + 18)) =
      fun k => 4 * W * t ^ 24 * (128 * W * t ^ 6) ^ k := by
    funext k
    rw [mul_pow, mul_pow, ← pow_mul]
    ring
  rw [hf, div_eq_mul_inv]
  exact hg

/-! ## The second rung -/

/-- Lemma `ly:lem:KPstep2`: `6 L³ (M+1) e^{-4dM} < 3.5·10⁻²¹` at `L = 8096`, `M = 4048`,
`d = 13/2500`. -/
theorem x4048 : 6 * (8096 : ℝ) ^ 3 * 4049 * Real.exp (-(210496 / 2500)) < 35 / 10 ^ 22 := by
  have ht := YangMills.CentreTwists.exp_ge_taylor (105248 / 160000) (by norm_num)
  have hc : (193053 / 100000 : ℝ) ≤ YangMills.CentreTwists.taylor7 (105248 / 160000) := by
    unfold YangMills.CentreTwists.taylor7; norm_num
  have hpow : Real.exp (210496 / 2500) = Real.exp (105248 / 160000) ^ 128 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hc128 : (193053 / 100000 : ℝ) ^ 128 ≤ Real.exp (210496 / 2500) := by
    rw [hpow]; exact pow_le_pow_left₀ (by norm_num) (hc.trans ht) 128
  have hpos : 0 < Real.exp (210496 / 2500) := Real.exp_pos _
  have hkey : 6 * (8096 : ℝ) ^ 3 * 4049 < 35 / 10 ^ 22 * (193053 / 100000 : ℝ) ^ 128 := by
    norm_num
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]
  nlinarith

theorem second_strip : (42 / 100000 : ℚ) + 35 / 10 ^ 22 < 43 / 100000 ∧
    (43 / 100000 : ℚ) < 2 / 1000 := by norm_num

end YangMills.DenseSites
