import Mathlib

/-!
# Global formulations of the single-cube test: the box factor fifteen and the Lipschitz bound

The finite and elementary steps behind the reductions of the single-cube test
`ψ_T(β) ≤ 1/4097` to one function of the coupling: the lemma that a datum at the cube `T₀`
gives the test on every cube `T ≥ 15 T₀`, the test scale `T*(β)` and the sandwich between it
and the test, the one-function criterion along a two-loop tuning, the Lipschitz bound
`48 T⁴` of the pressure in the coupling and the finite certificate on a compact coupling range.

* `box_factor_fifteen` (Lemma `lem:15`): `(32/63)¹⁵ < (32/4097)²`, while
  `(32/63)¹⁴ > (32/4097)²` and `(32/63)⁷ > 32/4097`, so `15` is the least factor for which the
  argument works.
* `half_power_lt`, `zero_one_tail`: `(32/63)^{15/2} < 32/4097`, so `(32/63)^t / 64 < 1/8194` for
  every real `t ≥ 15/2`.
* `test_from_fifteen` (Lemma `lem:15`): the zero–one law and `X ≤ ψ ≤ 2X`, taken as hypotheses,
  give `X(T) < 1/8194` and `ψ_T < 1/4097` on every cube `T ≥ 15 T₀`.
* `test_every_depth` (Theorem `thm:onefunction`): the global bound `T*(β) ≤ C e^{ℓ(β)}`, the
  two-loop calibration and the sandwich give the test at every depth on every box
  `M ≥ 30 C e^{C_ℓ}`.
* `plaquette_counts`, `lipschitz_of_monotone`, `finite_certificate`, `grid_triple` (Lemma
  `lem:lip`, Corollary `cor:certificate`): the counts `6 (2T)³ M = 48 T³ M` and `96 T⁴`, the
  Lipschitz bound of a difference of two nondecreasing Lipschitz functions, and both directions
  of the finite certificate on a compact range.
* `specific_heat_counts` (Lemma `lem:variance`, Theorem `thm:swap`): the counts
  `(2T)⁴/16 = T⁴`, `T⁴ · (1/4) · 6 = (3/2) T⁴` and `2 · 3 · (2T)³ = 48 T³` of the variance bound
  and of the Jensen swap bound.

The pressure, the partition functions and the zero–one law are not formalised; where a step
uses them, they enter as hypotheses.
-/

namespace YangMills.GlobalScales

/-! ## The box factor fifteen -/

/-- The datum at `T₀` gives the test from `15 T₀` on: the exact rational inequality
`(32/63)¹⁵ < (32/4097)²`; and the factor `15` is the least one for which the argument works,
since `(32/63)¹⁴ > (32/4097)²`, equivalently `(32/63)⁷ > 32/4097`. -/
theorem box_factor_fifteen :
    ((32 : ℚ) / 63) ^ 15 < (32 / 4097) ^ 2 ∧ ((32 : ℚ) / 4097) ^ 2 < (32 / 63) ^ 14 ∧
      (32 : ℚ) / 4097 < (32 / 63) ^ 7 := by
  norm_num

/-- `(32/63)^{15/2} < 32/4097`, from `(32/63)¹⁵ < (32/4097)²`. -/
theorem half_power_lt : ((32 : ℝ) / 63) ^ ((15 : ℝ) / 2) < 32 / 4097 := by
  have h0 : (0 : ℝ) ≤ ((32 : ℝ) / 63) ^ ((15 : ℝ) / 2) := by positivity
  have hsq : (((32 : ℝ) / 63) ^ ((15 : ℝ) / 2)) ^ 2 = ((32 : ℝ) / 63) ^ 15 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt : ((32 : ℝ) / 63) ^ 15 < (32 / 4097) ^ 2 := by norm_num
  nlinarith

/-- The zero–one law with `u = 32/63`: for every real `t ≥ 15/2`, `u^t / 64 < 1/8194`, since
`u^t ≤ u^{15/2} < 32/4097` and `32/(4097 · 64) = 1/8194`. -/
theorem zero_one_tail (t : ℝ) (ht : 15 / 2 ≤ t) : ((32 : ℝ) / 63) ^ t / 64 < 1 / 8194 := by
  have hmono : ((32 : ℝ) / 63) ^ t ≤ ((32 : ℝ) / 63) ^ ((15 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ht
  have := half_power_lt
  have h : ((32 : ℝ) / 63) ^ t < 32 / 4097 := lt_of_le_of_lt hmono this
  linarith

/-- The lemma "datum at `T₀` gives the test from `15 T₀` on". The bound `X(T) ≤ ψ_T ≤ 2 X(T)`
enters as `hF1` and the conclusion of the zero–one law, `X(T) < u^{T/(2T₀)}/64` for `T ≥ T₀`,
as `hF3`. Then `X(T) < 1/8194` and `ψ_T < 1/4097` for every cube `T ≥ 15 T₀`. -/
theorem test_from_fifteen (X ψ : ℕ → ℝ) (T₀ : ℕ) (hT₀ : 3 ≤ T₀)
    (hF1 : ∀ T, ψ T ≤ 2 * X T)
    (hF3 : ∀ T : ℕ, T₀ ≤ T → X T < ((32 : ℝ) / 63) ^ ((T : ℝ) / (2 * T₀)) / 64)
    (T : ℕ) (hT : 15 * T₀ ≤ T) : X T < 1 / 8194 ∧ ψ T < 1 / 4097 := by
  have hT0pos : (0 : ℝ) < T₀ := by exact_mod_cast (by omega : 0 < T₀)
  have hTT : (15 : ℝ) * T₀ ≤ T := by exact_mod_cast hT
  have hexp : (15 : ℝ) / 2 ≤ (T : ℝ) / (2 * T₀) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hX : X T < 1 / 8194 :=
    lt_trans (hF3 T (by omega)) (zero_one_tail _ hexp)
  refine ⟨hX, ?_⟩
  have := hF1 T
  linarith

/-- The one-function criterion along a tuning: if `T*(β) ≤ C e^{ℓ(β)}` for every `β` (the global
bound), the couplings satisfy the two-loop calibration `|ℓ(β_n) - n log L| ≤ C_ℓ`, and the
sandwich `T*(β) ≤ T/15 ⇒ test at (β, T)` holds, then the test holds at every depth `n` on the
box `M L^n / 2` for every `M ≥ 30 C e^{C_ℓ}`. -/
theorem test_every_depth (Tstar ℓ : ℝ → ℝ) (test : ℝ → ℝ → Prop)
    (sandwich : ∀ β T, Tstar β ≤ T / 15 → test β T)
    (C Cℓ L M : ℝ) (hC : 0 ≤ C) (hL : 0 < L) (hG : ∀ β, Tstar β ≤ C * Real.exp (ℓ β))
    (βseq : ℕ → ℝ) (hEB : ∀ n : ℕ, |ℓ (βseq n) - n * Real.log L| ≤ Cℓ)
    (hM : 30 * C * Real.exp Cℓ ≤ M) (n : ℕ) : test (βseq n) (M * L ^ n / 2) := by
  apply sandwich
  have h1 : ℓ (βseq n) ≤ n * Real.log L + Cℓ := by
    have := (abs_le.mp (hEB n)).2
    linarith
  have h2 : Real.exp (ℓ (βseq n)) ≤ L ^ n * Real.exp Cℓ := by
    calc Real.exp (ℓ (βseq n)) ≤ Real.exp (n * Real.log L + Cℓ) := Real.exp_le_exp.mpr h1
      _ = L ^ n * Real.exp Cℓ := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hL]
  have hLn : 0 ≤ L ^ n := pow_nonneg hL.le n
  calc Tstar (βseq n) ≤ C * Real.exp (ℓ (βseq n)) := hG _
    _ ≤ C * (L ^ n * Real.exp Cℓ) := mul_le_mul_of_nonneg_left h2 hC
    _ = (30 * C * Real.exp Cℓ) * L ^ n / 30 := by ring
    _ ≤ M * L ^ n / 30 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hM hLn
    _ = M * L ^ n / 2 / 15 := by ring

/-! ## The Lipschitz bound `48 T⁴` and the finite certificate -/

/-- The plaquette counts of the Lipschitz bound: a torus `(2T)³ × M` has `6 (2T)³ M = 48 T³ M`
plaquettes; so `log Z` of the cube `(2T)³ × T` has slope in `[0, 48 T⁴]`, and the two terms of
`ψ_T`, `2 log Z((2T)³ × T)` and `log Z((2T)⁴)`, have slopes in `[0, 96 T⁴]`. -/
theorem plaquette_counts (T M : ℕ) :
    6 * (2 * T) ^ 3 * M = 48 * T ^ 3 * M ∧ 6 * ((2 * T) ^ 3 * T) = 48 * T ^ 4 ∧
      2 * (48 * T ^ 4) = 96 * T ^ 4 ∧ 6 * (2 * T) ^ 4 = 96 * T ^ 4 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The Lipschitz lemma: the difference of two nondecreasing functions whose increments over
`[x, y]` are at most `L (y - x)` is `L`-Lipschitz. Applied with `log Z((2T)³ × T)` and
`T log λ₀`, both nondecreasing and `48 T⁴`-Lipschitz, it gives the bound
`|X(T; β') - X(T; β)| ≤ 48 T⁴ |β' - β|`. -/
theorem lipschitz_of_monotone (f g : ℝ → ℝ) (L : ℝ) (hf : Monotone f) (hg : Monotone g)
    (hfL : ∀ x y, x ≤ y → f y - f x ≤ L * (y - x))
    (hgL : ∀ x y, x ≤ y → g y - g x ≤ L * (y - x)) (x y : ℝ) :
    |(f x - g x) - (f y - g y)| ≤ L * |x - y| := by
  rcases le_total x y with hxy | hyx
  · have a1 := hf hxy; have a2 := hg hxy; have a3 := hfL x y hxy; have a4 := hgL x y hxy
    rw [abs_sub_comm x y, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y - x), abs_le]
    constructor <;> linarith
  · have a1 := hf hyx; have a2 := hg hyx; have a3 := hfL y x hyx; have a4 := hgL y x hyx
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x - y), abs_le]
    constructor <;> linarith

/-- The finite certificate on a compact range, first direction: a triple `(β_i, h_i, T_i)` with
`X(T_i; β_i) + 48 T_i⁴ h_i ≤ 1/8192` gives `X(T_i; β) ≤ 1/8192` on `[β_i - h_i, β_i + h_i]`,
by the Lipschitz bound. -/
theorem finite_certificate (X : ℝ → ℝ) (T : ℕ) (βi h : ℝ)
    (hlip : ∀ β β', |X β - X β'| ≤ 48 * (T : ℝ) ^ 4 * |β - β'|)
    (hcert : X βi + 48 * (T : ℝ) ^ 4 * h ≤ 1 / 8192) (β : ℝ) (hβ : |β - βi| ≤ h) :
    X β ≤ 1 / 8192 := by
  have h1 := hlip β βi
  have h2 : 48 * (T : ℝ) ^ 4 * |β - βi| ≤ 48 * (T : ℝ) ^ 4 * h :=
    mul_le_mul_of_nonneg_left hβ (by positivity)
  have h3 := (abs_le.mp h1).2
  linarith

/-- The finite certificate, converse direction: if `X(T; β) < 1/8194` on the range, the grid of
mesh `h = (1/8192 - 1/8194)/(48 T⁴)` gives triples `(β_i, h, T)` with
`X(T; β_i) + 48 T⁴ h ≤ 1/8192`. -/
theorem grid_triple (T : ℕ) (hT : 1 ≤ T) (x : ℝ) (hx : x < 1 / 8194) :
    0 < (1 / 8192 - 1 / 8194 : ℝ) / (48 * (T : ℝ) ^ 4) ∧
      x + 48 * (T : ℝ) ^ 4 * ((1 / 8192 - 1 / 8194 : ℝ) / (48 * (T : ℝ) ^ 4)) ≤ 1 / 8192 := by
  have hT' : (0 : ℝ) < 48 * (T : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ T := by exact_mod_cast hT
    positivity
  refine ⟨div_pos (by norm_num) hT', ?_⟩
  rw [mul_div_cancel₀ _ hT'.ne']
  linarith

/-- The counts of the variance bound and of the Jensen swap bound: the links `(x, 1)` with all
coordinates of `x` even are `(2T)⁴/16 = T⁴` in number, `T⁴ · (1/4) · 6 = (3/2) T⁴` (so
`Var S ≥ (3/2) T⁴ e^{-24β}`), the midpoint factor is `(1/8) · (3/2) = 3/16`, and the cut of the
swap bound has `2 · 3 · (2T)³ = 48 T³` plaquettes. -/
theorem specific_heat_counts (T : ℕ) :
    (2 * T) ^ 4 / 16 = T ^ 4 ∧ ((T : ℝ) ^ 4 * (1 / 4) * 6 = 3 / 2 * (T : ℝ) ^ 4) ∧
      ((1 : ℝ) / 8 * (3 / 2) = 3 / 16) ∧ 2 * 3 * (2 * T) ^ 3 = 48 * T ^ 3 := by
  refine ⟨?_, by ring, by norm_num, by ring⟩
  have : (2 * T) ^ 4 = 16 * T ^ 4 := by ring
  rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

end YangMills.GlobalScales
