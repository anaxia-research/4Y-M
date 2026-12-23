import Mathlib
import YangMills.StarSources

/-!
# Zero-free cells along `[0, 109/300]`: ball counts in `D₄` and the exact cell conditions

The finite and exact parts of the uniform zero-free neighbourhood of the Wilson partition
functions along the real segment `[-109/300, 109/300]` (Theorem `thm:main`): the counts
`s̄_r = 16r³ + 8r` and `n̄_r = (2r² + 2r + 1)²` of Lemma `lem:count`, the admissible one-star
constants `γ̄` of `eq:gammabar`, and the conditions (C1)–(C3) of Theorem `thm:general` for the last
two lines of Table `tab:cells` (`b̄ = 9/25` and `b̄ = 109/300`), in exact rational arithmetic.

* `nbar_succ`: `n̄_{r+1} = n̄_r + s̄_{r+1}`, so the sphere count is the difference of ball counts.
* `ballCount`, `ball_counts`: the number of `x ∈ D₄ = {x ∈ ℤ⁴ : Σ xᵢ even}` with
  `max(‖x‖_∞, ‖x‖₁/2) ≤ r` is `1, 25, 169, 625, 1681, 3721, 7225 = n̄_r` for `r = 0, …, 6`,
  by exact enumeration (the five values `r ≤ 4` fix the degree-four Ehrhart polynomial).
* `gammaBar_9_25`, `gammaBar_last`: `c s(c) ≤ 981/5914` for `b ≤ 9/25` and
  `θ₃ c s(c) ≤ 999/6000 = 333/2000` for `b ≤ 109/300`, with `c = b/4`.
* `cell_9_25`, `cell_last`: (C1) `6γ̄q < 1`, (C2) `ω = 48 s̄_ℓ κ ε ≤ 1` and (C3)
  `ρ = e^{24 n̄_{ℓ-1} ε} - 1 < 1` for the two lines, with the exact rational parameters
  `q`, `ℓ`, `κ`, `ε`; in particular `ε = 2.436 · 10⁻⁴¹` at `109/300`.

The graph distance on `D₄` (Lemma `lem:count`(i)), Ehrhart's theorem, the induction on free stars
and condition (C4) (which involves `π`, `cos ω` and `e^{2ω}`) are not formalised here.
-/

namespace YangMills.ZeroFreeCells

open YangMills.StrongCoupling.StarThreshold YangMills.StarSources

/-! ## Counting in `D₄` -/

/-- The sphere bound `s̄_r = 16r³ + 8r`. -/
def sbar (r : ℕ) : ℕ := 16 * r ^ 3 + 8 * r

/-- The ball bound `n̄_r = (2r² + 2r + 1)²`. -/
def nbar (r : ℕ) : ℕ := (2 * r ^ 2 + 2 * r + 1) ^ 2

/-- `n̄_{r+1} = n̄_r + s̄_{r+1}`: the sphere of radius `r + 1` has `n̄_{r+1} - n̄_r = s̄_{r+1}`
points. -/
theorem nbar_succ (r : ℕ) : nbar (r + 1) = nbar r + sbar (r + 1) := by
  unfold nbar sbar; ring

/-- `Σ_{k < n} f k`. -/
def sumR : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

/-- The number of points `x ∈ D₄` with `‖x‖_∞ ≤ r` and `‖x‖₁ ≤ 2r`, that is
`max(‖x‖_∞, ‖x‖₁/2) ≤ r`. A coordinate `xᵢ ∈ [-r, r]` is encoded as `aᵢ = xᵢ + r ∈ [0, 2r]`, so
`|xᵢ| = (aᵢ - r) + (r - aᵢ)` in truncated subtraction and `Σ xᵢ` is even iff `Σ aᵢ` is. -/
def ballCount (r : ℕ) : ℕ :=
  sumR (2 * r + 1) fun a => sumR (2 * r + 1) fun b => sumR (2 * r + 1) fun c =>
    sumR (2 * r + 1) fun d =>
      if (a + b + c + d) % 2 = 0 ∧
          (a - r) + (r - a) + ((b - r) + (r - b)) + ((c - r) + (r - c)) +
            ((d - r) + (r - d)) ≤ 2 * r
      then 1 else 0

set_option maxRecDepth 100000 in
/-- Lemma `lem:count`(ii), the enumeration: the balls `{x ∈ D₄ : max(‖x‖_∞, ‖x‖₁/2) ≤ r}` have
`1, 25, 169, 625, 1681, 3721, 7225` points for `r = 0, …, 6`, and these are `n̄_r`. -/
theorem ball_counts :
    ballCount 0 = 1 ∧ ballCount 1 = 25 ∧ ballCount 2 = 169 ∧ ballCount 3 = 625 ∧
      ballCount 4 = 1681 ∧ ballCount 5 = 3721 ∧ ballCount 6 = 7225 ∧
      ∀ r, r ≤ 6 → ballCount r = nbar r := by
  have h : ∀ r, r < 7 → ballCount r = nbar r := by decide +kernel
  refine ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num),
    h 4 (by norm_num), h 5 (by norm_num), h 6 (by norm_num), fun r hr => h r (by omega)⟩

/-! ## The one-star constants -/

/-- `eq:gammabar` for `b̄ ≤ 9/25`: `c s(c) ≤ 981/5914 = λ(9/100)/6` for `0 ≤ b ≤ 9/25`,
`c = b/4`. -/
theorem gammaBar_9_25 (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 9 / 25) :
    b / 4 * s (b / 4) ≤ 981 / 5914 := by
  have := lam_le_of_le (b / 4) (by positivity) (by linarith)
  unfold lam at this
  linarith

/-- `eq:gammabar` for `9/25 < b̄ ≤ 109/300`: `γ''' = θ₃ c s(c) ≤ 999/6000 = 333/2000`, from
`6γ''' ≤ 1 - 10⁻³`. -/
theorem gammaBar_last (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 109 / 300) :
    theta3 b * (b / 4 * s (b / 4)) ≤ 333 / 2000 := by
  have := sources_margin b h0 h1
  unfold lam at this
  linarith

/-! ## Conditions (C1)–(C3) -/

/-- `ρ = e^x - 1 ≤ x/(1 - x)` for `0 ≤ x < 1`. -/
theorem rho_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) : Real.exp x - 1 ≤ x / (1 - x) := by
  have h := Real.exp_bound_div_one_sub_of_interval h0 h1
  have hp : 0 < 1 - x := by linarith
  have : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
  linarith

/-- The line `b̄ = 9/25` of Table `tab:cells`: `γ̄ = 981/5914`, `q = 118273/117720`,
`ℓ = 17739`, `κ = 27239140730625978368`, `ε = 1711 · 2⁻¹ · 10⁻³⁸ = 3.422 · 10⁻³⁶`.
(C1) `6γ̄q = 1 - 7/118280`; (C2) `0.3995 < ω < 0.3996`; (C3) `ρ < 3.26 · 10⁻¹⁷`. -/
theorem cell_9_25 :
    let γ : ℝ := 981 / 5914
    let q : ℝ := 118273 / 117720
    let ℓ : ℕ := 17739
    let κ : ℝ := 27239140730625978368
    let ε : ℝ := 1711 / (5 * 10 ^ 38)
    (1 ≤ q ∧ 2 ≤ ℓ ∧ 1 ≤ κ) ∧
      6 * γ * q = 1 - 7 / 118280 ∧
      (0.3995 < 48 * (sbar ℓ : ℝ) * κ * ε ∧ 48 * (sbar ℓ : ℝ) * κ * ε < 0.3996) ∧
      Real.exp (24 * (nbar (ℓ - 1) : ℝ) * ε) - 1 < 3.26e-17 := by
  intro γ q ℓ κ ε
  have hx : (24 * (nbar (ℓ - 1) : ℝ) * ε) < 1 := by
    simp only [ℓ, ε, nbar]; norm_num
  have hx0 : 0 ≤ 24 * (nbar (ℓ - 1) : ℝ) * ε := by positivity
  refine ⟨⟨by norm_num [q], by norm_num [ℓ], by norm_num [κ]⟩, by norm_num [γ, q], ?_, ?_⟩
  · simp only [ℓ, κ, ε, sbar]; norm_num
  · refine lt_of_le_of_lt (rho_le _ hx0 hx) ?_
    simp only [ℓ, ε, nbar]; norm_num

/-- The line `b̄ = 109/300` of Table `tab:cells`: `γ̄ = 333/2000`, `q = 79999/79920`,
`ℓ = 96614`, `κ = 23684505243084707069952`, `ε = 609/(25 · 10⁴²) = 2.436 · 10⁻⁴¹`.
(C1) `6γ̄q = 1 - 1/80000`; (C2) `0.3995 < ω < 0.3996`; (C3) `ρ < 2.04 · 10⁻¹⁹`. -/
theorem cell_last :
    let γ : ℝ := 333 / 2000
    let q : ℝ := 79999 / 79920
    let ℓ : ℕ := 96614
    let κ : ℝ := 23684505243084707069952
    let ε : ℝ := 609 / (25 * 10 ^ 42)
    (1 ≤ q ∧ 2 ≤ ℓ ∧ 1 ≤ κ) ∧
      6 * γ * q = 1 - 1 / 80000 ∧
      (0.3995 < 48 * (sbar ℓ : ℝ) * κ * ε ∧ 48 * (sbar ℓ : ℝ) * κ * ε < 0.3996) ∧
      Real.exp (24 * (nbar (ℓ - 1) : ℝ) * ε) - 1 < 2.04e-19 ∧
      2.4e-41 < ε := by
  intro γ q ℓ κ ε
  have hx : (24 * (nbar (ℓ - 1) : ℝ) * ε) < 1 := by
    simp only [ℓ, ε, nbar]; norm_num
  have hx0 : 0 ≤ 24 * (nbar (ℓ - 1) : ℝ) * ε := by positivity
  refine ⟨⟨by norm_num [q], by norm_num [ℓ], by norm_num [κ]⟩, by norm_num [γ, q], ?_, ?_,
    by norm_num [ε]⟩
  · simp only [ℓ, κ, ε, sbar]; norm_num
  · refine lt_of_le_of_lt (rho_le _ hx0 hx) ?_
    simp only [ℓ, ε, nbar]; norm_num

end YangMills.ZeroFreeCells
