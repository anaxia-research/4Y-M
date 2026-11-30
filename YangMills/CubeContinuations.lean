import Mathlib
import YangMills.SurfaceGrowth
import YangMills.DenseSites

/-!
# Surface patches and continuations by cubes (Section `ly:sec:dense`)

A cube move replaces a plaquette by the other five plaquettes of a unit `3`-cube through it, and
multiplies the weight by `a_j⁴ ≤ z⁴`, `z = a_{1/2}(b)`. Recording the moves as ordered trees, one
for each plaquette of a core, the tree sums obey `T₀ = 1`, `T_{m+1} = 1 + 4 z⁴ T_m⁵`.

* `cubes_through_plaquette`: in four dimensions a plaquette lies in exactly `4` unit `3`-cubes.
* `tree_le` (Lemma `ly:lem:continuations`): if `1 + 4 z⁴ t⁵ ≤ t` with `t ≥ 1`, then `T_m ≤ t`
  for every `m`.
* `fixed1`, `fixed2`, `family1`, `family2`, `cbox2` (Lemma `ly:lem:continuations`): the fixed
  points `t = 1.002`, `t = 1.009` at the ends of the first and second strips, the bound
  `c_□(0.866528) < 3.4465·10⁻⁴`, and the totals `64 c_□⁷ t⁴² < 1.55·10⁻²⁹` and `< 5.39·10⁻²³`.
* `patch_norm_sum` (Lemma `ly:lem:patch`(iii)): the geometric sum `Σ_m z^{2A} θ^{2Am}`.
-/

namespace YangMills.CubeContinuations

open YangMills.SurfaceGrowth

/-- The unit `3`-cubes through a plaquette in the plane of the axes `0, 1` extend along one of
the other two axes, in one of two directions. -/
theorem cubes_through_plaquette :
    ((Finset.univ : Finset (Fin 4)).filter fun ρ => ρ ≠ 0 ∧ ρ ≠ 1).card * 2 = 4 := by
  decide

/-- The tree sums of depth at most `m`. -/
noncomputable def T (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => 1 + 4 * z ^ 4 * T z m ^ 5

/-- Lemma `ly:lem:continuations`: the tree sums stay below any `t ≥ 1` with
`1 + 4 z⁴ t⁵ ≤ t`. -/
theorem tree_le (z t : ℝ) (ht : 1 ≤ t) (hfix : 1 + 4 * z ^ 4 * t ^ 5 ≤ t) :
    ∀ m, 1 ≤ T z m ∧ T z m ≤ t := by
  intro m
  induction m with
  | zero => simp [T, ht]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    have hz : 0 ≤ 4 * z ^ 4 := by positivity
    have h0 : 0 ≤ T z m := by linarith
    have hp : T z m ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ h0 h2 5
    refine ⟨?_, ?_⟩
    · simp only [T]
      have : 0 ≤ 4 * z ^ 4 * T z m ^ 5 := by positivity
      linarith
    · simp only [T]
      have : 4 * z ^ 4 * T z m ^ 5 ≤ 4 * z ^ 4 * t ^ 5 := mul_le_mul_of_nonneg_left hp hz
      linarith

/-- The fixed point at the end of the first strip, `z < 0.14785`, `t = 1.002`. -/
theorem fixed1 : 1 + 4 * (14785 / 100000 : ℚ) ^ 4 * (1002 / 1000) ^ 5 < 100194 / 100000 ∧
    (100194 / 100000 : ℚ) < 1002 / 1000 := by
  norm_num

/-- The fixed point at the end of the second strip, `z < 0.21016`, `t = 1.009`. -/
theorem fixed2 : 1 + 4 * (21016 / 100000 : ℚ) ^ 4 * (1009 / 1000) ^ 5 < 100817 / 100000 ∧
    (100817 / 100000 : ℚ) < 1009 / 1000 := by
  norm_num

/-- `64 c_□⁷ (1.002)⁴² < 1.55·10⁻²⁹`, with the certified `c_□(0.600203) ≤ Zn 6`. -/
theorem family1 : 64 * Zn 6 ^ 7 * (1002 / 1000 : ℚ) ^ 42 < 155 / 10 ^ 31 := by
  decide +kernel

/-- `x = θ⁶` with `θ = 0.866528 / 6`. -/
def x2 : ℚ := (866528 / 6000000) ^ 6

/-- `c_□ ≤ z⁶ (4 - 3x + x²)/(1 - x)³ < 3.4465·10⁻⁴` at `b = 0.866528`, `z < 0.21016`. -/
theorem cbox2 :
    (21016 / 100000 : ℚ) ^ 6 * (4 - 3 * x2 + x2 ^ 2) / (1 - x2) ^ 3 < 34465 / 10 ^ 8 := by
  decide +kernel

/-- `64 c_□⁷ (1.009)⁴² < 5.39·10⁻²³` at the end of the second strip. -/
theorem family2 : 64 * (34465 / 10 ^ 8 : ℚ) ^ 7 * (1009 / 1000) ^ 42 < 539 / 10 ^ 25 := by
  norm_num

/-- Lemma `ly:lem:patch`(iii): the geometric sum over spins, `Σ_m z^{2A} θ^{2Am}`. -/
theorem patch_norm_sum (z θ : ℝ) (A : ℕ) (h0 : 0 ≤ θ) (h1 : θ < 1) (hA : 0 < A) :
    HasSum (fun m : ℕ => z ^ (2 * A) * θ ^ (2 * A * m)) (z ^ (2 * A) / (1 - θ ^ (2 * A))) := by
  have hq0 : 0 ≤ θ ^ (2 * A) := by positivity
  have hq1 : θ ^ (2 * A) < 1 := pow_lt_one₀ h0 h1 (by omega)
  have hg := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (z ^ (2 * A))
  have hf : (fun m : ℕ => z ^ (2 * A) * θ ^ (2 * A * m)) =
      fun m => z ^ (2 * A) * (θ ^ (2 * A)) ^ m := by
    funext m
    rw [← pow_mul]
  rw [hf, div_eq_mul_inv]
  exact hg

end YangMills.CubeContinuations
