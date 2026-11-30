import Mathlib
import YangMills.OrbitBound

/-!
# Convex elongation, fractional steps and a larger constant in the orbit bound

* `logsum_convex`: for finitely many `r i ≥ 0` and `a < b < c`,
  `(∑ r^b)^(c-a) ≤ (∑ r^a)^(c-b) (∑ r^c)^(b-a)`, by Hölder's inequality: the trace
  `ℓ ↦ ∑ r_i^ℓ` is log-convex (the finite form of Lemma `sc:lem:zetaconvex`).
* `elongation_convex`: the exchange identity, the convexity of the dual free energy and the
  monotonicity of the short trace give the elongation factor `(m-T)/(m₀-T)`
  (Lemma `sc:lem:convexelong`); `side_factor`, `compose_three`: the factor `2k-1` per side
  and the composition of three elongations (Corollary `sc:cor:fracstep`).
* `frac_step`, `frac_step_nat`: one fractional step `T → kT` in exact integer arithmetic.
* `chain_two_thousandths`, `orbit_datum_frac`: Corollary `ly:cor:orbit2`. From
  `X(S) ≤ 20336 · 10⁻⁷`, twenty-two fractional steps on the grid `S/4` reach
  `X(31 S) ≤ 911 · 10⁻⁷`, and `ψ ≤ 2X` gives the one-cube datum `ψ < 1/4097`; with an orbit
  rise of at most `2 · 10⁻³` and `Y 0 ≤ 3.36 · 10⁻⁵` this holds at the top of every orbit.
-/

namespace YangMills.FractionalSteps

open YangMills.OrbitBound

/-- **Log-convexity of a finite trace** (Hölder). For `r i ≥ 0` and `a < b < c`,
`(∑ r^b)^(c-a) ≤ (∑ r^a)^(c-b) · (∑ r^c)^(b-a)`. -/
theorem logsum_convex {ι : Type*} (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i)
    (a b c : ℕ) (hab : a < b) (hbc : b < c) :
    (∑ i ∈ s, r i ^ b) ^ (c - a) ≤
      (∑ i ∈ s, r i ^ a) ^ (c - b) * (∑ i ∈ s, r i ^ c) ^ (b - a) := by
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
  have hca : (0 : ℝ) < (c : ℝ) - a := by linarith
  set θ : ℝ := ((c : ℝ) - b) / ((c : ℝ) - a) with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) hca
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hca]; linarith
  have hexp : (a : ℝ) * θ + c * (1 - θ) = b := by
    rw [hθ]; field_simp; ring
  have key : ∀ i ∈ s, (r i ^ a) ^ θ * (r i ^ c) ^ (1 - θ) = r i ^ b := by
    intro i hi
    have h0 := hr i hi
    have hb0 : (a : ℝ) * θ + c * (1 - θ) ≠ 0 := by
      rw [hexp]; exact_mod_cast (show b ≠ 0 by omega)
    rw [← Real.rpow_natCast (r i) a, ← Real.rpow_natCast (r i) c, ← Real.rpow_mul h0,
      ← Real.rpow_mul h0, ← Real.rpow_add' h0 hb0, hexp, Real.rpow_natCast]
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg s (Real.HolderConjugate.inv_one_sub_inv hθ0 hθ1)
    (f := fun i => (r i ^ a) ^ θ) (g := fun i => (r i ^ c) ^ (1 - θ))
    (fun i hi => Real.rpow_nonneg (pow_nonneg (hr i hi) _) _)
    (fun i hi => Real.rpow_nonneg (pow_nonneg (hr i hi) _) _)
  have e1 : ∀ i ∈ s, ((r i ^ a) ^ θ) ^ θ⁻¹ = r i ^ a := fun i hi =>
    Real.rpow_rpow_inv (pow_nonneg (hr i hi) _) hθ0.ne'
  have e2 : ∀ i ∈ s, ((r i ^ c) ^ (1 - θ)) ^ (1 - θ)⁻¹ = r i ^ c := fun i hi =>
    Real.rpow_rpow_inv (pow_nonneg (hr i hi) _) (by linarith)
  rw [Finset.sum_congr rfl key, Finset.sum_congr rfl e1, Finset.sum_congr rfl e2,
    one_div, inv_inv, one_div, inv_inv] at hH
  have hA : 0 ≤ ∑ i ∈ s, r i ^ a := Finset.sum_nonneg fun i hi => pow_nonneg (hr i hi) _
  have hB : 0 ≤ ∑ i ∈ s, r i ^ c := Finset.sum_nonneg fun i hi => pow_nonneg (hr i hi) _
  have hS : 0 ≤ ∑ i ∈ s, r i ^ b := Finset.sum_nonneg fun i hi => pow_nonneg (hr i hi) _
  have hP := pow_le_pow_left₀ hS hH (c - a)
  rw [mul_pow, ← Real.rpow_mul_natCast hA, ← Real.rpow_mul_natCast hB] at hP
  have t1 : θ * ((c - a : ℕ) : ℝ) = ((c - b : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hθ]; field_simp
  have t2 : (1 - θ) * ((c - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hθ]; field_simp; ring
  rw [t1, t2, Real.rpow_natCast, Real.rpow_natCast] at hP
  exact hP

/-- **Convex elongation** (Lemma `sc:lem:convexelong`). With the exchange identity
`L(μ) = μ ζ(T) - T ζ(μ) + Y(μ)` at `μ = m₀, m`, the convexity
`(m-T) ζ(m₀) ≤ (m-m₀) ζ(T) + (m₀-T) ζ(m)` and `0 ≤ Y(m) ≤ Y(m₀)`,
one has `L(m) ≤ (m-T)/(m₀-T) · L(m₀)`. -/
theorem elongation_convex (m m₀ T zT zm₀ zm Ym Ym₀ : ℝ) (hT : 0 < T) (h₀ : T < m₀)
    (h₁ : m₀ ≤ m) (hconv : (m - T) * zm₀ ≤ (m - m₀) * zT + (m₀ - T) * zm)
    (hY : Ym ≤ Ym₀) (hY₀ : 0 ≤ Ym₀) :
    m * zT - T * zm + Ym ≤ (m - T) / (m₀ - T) * (m₀ * zT - T * zm₀ + Ym₀) := by
  have hd : 0 < m₀ - T := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  have h1 := mul_le_mul_of_nonneg_left hconv hT.le
  have h2 : (m₀ - T) * Ym ≤ (m₀ - T) * Ym₀ := mul_le_mul_of_nonneg_left hY hd.le
  have h3 : (m₀ - T) * Ym₀ ≤ (m - T) * Ym₀ := mul_le_mul_of_nonneg_right (by linarith) hY₀
  nlinarith

/-- The elongation factor of one side from `2T` to `2T'` is `2k-1` with `k = T'/T`. -/
theorem side_factor (T T' : ℝ) (hT : 0 < T) : (2 * T' - T) / (2 * T - T) = 2 * (T' / T) - 1 := by
  field_simp; ring

/-- Three elongations compose. -/
theorem compose_three (L₁ L₂ L₃ L₄ k₁ k₂ k₃ : ℝ) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂)
    (h₁ : L₁ ≤ k₁ * L₂) (h₂ : L₂ ≤ k₂ * L₃) (h₃ : L₃ ≤ k₃ * L₄) :
    L₁ ≤ k₁ * k₂ * k₃ * L₄ := by
  have a := mul_le_mul_of_nonneg_left h₃ hk₂
  have b := mul_le_mul_of_nonneg_left (h₂.trans a) hk₁
  calc L₁ ≤ k₁ * L₂ := h₁
    _ ≤ k₁ * (k₂ * (k₃ * L₄)) := b
    _ = k₁ * k₂ * k₃ * L₄ := by ring

/-- **One fractional step.** If `0 ≤ x ≤ c`, `K c < 1`, `(e^{x'} - 1)^q ≤ (e^{K x} - 1)^p`
and `(K c/(1 - K c))^p ≤ z^q`, then `x' ≤ z`. -/
theorem frac_step (x c K x' z : ℝ) (p q : ℕ) (hq : q ≠ 0) (hx : 0 ≤ x) (hxc : x ≤ c)
    (hK : 0 ≤ K) (hKc : K * c < 1) (hx' : 0 ≤ x')
    (hs : (Real.exp x' - 1) ^ q ≤ (Real.exp (K * x) - 1) ^ p) (hz : 0 ≤ z)
    (hcert : (K * c / (1 - K * c)) ^ p ≤ z ^ q) : x' ≤ z := by
  have hKx : K * x ≤ K * c := mul_le_mul_of_nonneg_left hxc hK
  have e0 : 0 ≤ Real.exp (K * x) - 1 := by
    have := Real.add_one_le_exp (K * x); nlinarith [mul_nonneg hK hx]
  have e1 := exp_sub_one_le (K * x) (by linarith)
  have e2 : K * x / (1 - K * x) ≤ K * c / (1 - K * c) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have e3 : (Real.exp (K * x) - 1) ^ p ≤ (K * c / (1 - K * c)) ^ p :=
    pow_le_pow_left₀ e0 (e1.trans e2) p
  have e4 : (Real.exp x' - 1) ^ q ≤ z ^ q := hs.trans (e3.trans hcert)
  have e5 : 0 ≤ Real.exp x' - 1 := by have := Real.add_one_le_exp x'; linarith
  have e6 : Real.exp x' - 1 ≤ z := (pow_le_pow_iff_left₀ e5 hz hq).mp e4
  have := Real.add_one_le_exp x'
  linarith

/-- **One fractional step in integers.** The step from the time `a` to the time `b` on a grid,
`w = 2b - a`: if `x ≤ n·10⁻⁷`, `w³ n < a³ 10⁷` and the integer inequality
`(w³ n)^b (10⁷)^a ≤ n'^a (a³ 10⁷ - w³ n)^b` holds, then `x' ≤ n'·10⁻⁷`. -/
theorem frac_step_nat (a b w n n' : ℕ) (x x' : ℝ) (hx : 0 ≤ x) (hx' : 0 ≤ x') (ha : 0 < a)
    (hw : w + a = 2 * b) (hxn : x ≤ (n : ℝ) / 10 ^ 7)
    (hs : (Real.exp x' - 1) ^ a ≤
      (Real.exp (((2 * (b : ℝ) - (a : ℝ)) / (a : ℝ)) ^ 3 * x) - 1) ^ b)
    (hlt : w ^ 3 * n < a ^ 3 * 10 ^ 7)
    (hcert : (w ^ 3 * n) ^ b * (10 ^ 7) ^ a ≤ n' ^ a * (a ^ 3 * 10 ^ 7 - w ^ 3 * n) ^ b) :
    x' ≤ (n' : ℝ) / 10 ^ 7 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hw' : (2 * (b : ℝ) - (a : ℝ)) = (w : ℝ) := by
    have : ((w + a : ℕ) : ℝ) = ((2 * b : ℕ) : ℝ) := by rw [hw]
    push_cast at this; linarith
  rw [hw'] at hs
  have hlt' : (w : ℝ) ^ 3 * n < (a : ℝ) ^ 3 * 10 ^ 7 := by exact_mod_cast hlt
  have hv : (0 : ℝ) < (a : ℝ) ^ 3 * 10 ^ 7 - (w : ℝ) ^ 3 * n := by linarith
  have hKc : ((w : ℝ) / a) ^ 3 * ((n : ℝ) / 10 ^ 7) =
      (w : ℝ) ^ 3 * n / ((a : ℝ) ^ 3 * 10 ^ 7) := by
    field_simp
  have hKc1 : ((w : ℝ) / a) ^ 3 * ((n : ℝ) / 10 ^ 7) < 1 := by
    rw [hKc, div_lt_one (by positivity)]; exact hlt'
  have hfrac : ((w : ℝ) / a) ^ 3 * ((n : ℝ) / 10 ^ 7) /
      (1 - ((w : ℝ) / a) ^ 3 * ((n : ℝ) / 10 ^ 7)) =
      (w : ℝ) ^ 3 * n / ((a : ℝ) ^ 3 * 10 ^ 7 - (w : ℝ) ^ 3 * n) := by
    rw [hKc]
    have : (0 : ℝ) < (a : ℝ) ^ 3 * 10 ^ 7 := by positivity
    field_simp
  have hcert' : ((w : ℝ) ^ 3 * n) ^ b * (10 ^ 7) ^ a ≤
      (n' : ℝ) ^ a * ((a : ℝ) ^ 3 * 10 ^ 7 - (w : ℝ) ^ 3 * n) ^ b := by
    have hsub : ((a ^ 3 * 10 ^ 7 - w ^ 3 * n : ℕ) : ℝ) = (a : ℝ) ^ 3 * 10 ^ 7 - (w : ℝ) ^ 3 * n := by
      rw [Nat.cast_sub hlt.le]; push_cast; ring
    rw [← hsub]
    exact_mod_cast hcert
  refine frac_step x ((n : ℝ) / 10 ^ 7) (((w : ℝ) / a) ^ 3) x' ((n' : ℝ) / 10 ^ 7) b a
    (by omega) hx hxn (by positivity) hKc1 hx' hs (by positivity) ?_
  rw [hfrac, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The grid of the chain, in units of `S/4`: `4, 5, …, 17, 19, 21, 24, 27, 31, 37, 46, 62, 124`. -/
def grid : ℕ → ℕ := fun j =>
  [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 24, 27, 31, 37, 46, 62, 124].getD j 0

/-- **Twenty-two fractional steps** (Corollary `ly:cor:orbit2`). If `X j ≥ 0` is the pressure at
the time `grid j · S/4`, each step obeys the fractional bound of Corollary `sc:cor:fracstep`,
and `X 0 ≤ 20336 · 10⁻⁷`, then `X 22 ≤ 911 · 10⁻⁷`. -/
theorem chain_two_thousandths (X : ℕ → ℝ) (h0 : ∀ j, 0 ≤ X j)
    (hs : ∀ j < 22, (Real.exp (X (j + 1)) - 1) ^ (grid j) ≤
      (Real.exp (((2 * (grid (j + 1) : ℝ) - (grid j : ℝ)) / (grid j : ℝ)) ^ 3 * X j) - 1) ^
        (grid (j + 1)))
    (hX : X 0 ≤ ((20336 : ℕ) : ℝ) / 10 ^ 7) : X 22 ≤ ((911 : ℕ) : ℝ) / 10 ^ 7 := by
  have a1 : X 1 ≤ ((19926 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 4 5 6 20336 19926 (X 0) (X 1) (h0 0) (h0 1) (by norm_num) (by norm_num) (hX)
      (hs 0 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a2 : X 2 ≤ ((19419 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 5 6 7 19926 19419 (X 1) (X 2) (h0 1) (h0 2) (by norm_num) (by norm_num) (a1)
      (hs 1 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a3 : X 3 ≤ ((18876 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 6 7 8 19419 18876 (X 2) (X 3) (h0 2) (h0 3) (by norm_num) (by norm_num) (a2)
      (hs 2 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a4 : X 4 ≤ ((18322 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 7 8 9 18876 18322 (X 3) (X 4) (h0 3) (h0 4) (by norm_num) (by norm_num) (a3)
      (hs 3 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a5 : X 5 ≤ ((17770 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 8 9 10 18322 17770 (X 4) (X 5) (h0 4) (h0 5) (by norm_num) (by norm_num) (a4)
      (hs 4 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a6 : X 6 ≤ ((17226 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 9 10 11 17770 17226 (X 5) (X 6) (h0 5) (h0 6) (by norm_num) (by norm_num) (a5)
      (hs 5 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a7 : X 7 ≤ ((16693 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 10 11 12 17226 16693 (X 6) (X 7) (h0 6) (h0 7) (by norm_num) (by norm_num) (a6)
      (hs 6 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a8 : X 8 ≤ ((16173 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 11 12 13 16693 16173 (X 7) (X 8) (h0 7) (h0 8) (by norm_num) (by norm_num) (a7)
      (hs 7 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a9 : X 9 ≤ ((15667 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 12 13 14 16173 15667 (X 8) (X 9) (h0 8) (h0 9) (by norm_num) (by norm_num) (a8)
      (hs 8 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a10 : X 10 ≤ ((15175 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 13 14 15 15667 15175 (X 9) (X 10) (h0 9) (h0 10) (by norm_num) (by norm_num) (a9)
      (hs 9 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a11 : X 11 ≤ ((14698 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 14 15 16 15175 14698 (X 10) (X 11) (h0 10) (h0 11) (by norm_num) (by norm_num) (a10)
      (hs 10 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a12 : X 12 ≤ ((14235 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 15 16 17 14698 14235 (X 11) (X 12) (h0 11) (h0 12) (by norm_num) (by norm_num) (a11)
      (hs 11 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a13 : X 13 ≤ ((13786 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 16 17 18 14235 13786 (X 12) (X 13) (h0 12) (h0 13) (by norm_num) (by norm_num) (a12)
      (hs 12 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a14 : X 14 ≤ ((12938 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 17 19 21 13786 12938 (X 13) (X 14) (h0 13) (h0 14) (by norm_num) (by norm_num) (a13)
      (hs 13 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a15 : X 15 ≤ ((12137 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 19 21 23 12938 12137 (X 14) (X 15) (h0 14) (h0 15) (by norm_num) (by norm_num) (a14)
      (hs 14 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a16 : X 16 ≤ ((11042 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 21 24 27 12137 11042 (X 15) (X 16) (h0 15) (h0 16) (by norm_num) (by norm_num) (a15)
      (hs 15 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a17 : X 17 ≤ ((10036 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 24 27 30 11042 10036 (X 16) (X 17) (h0 16) (h0 17) (by norm_num) (by norm_num) (a16)
      (hs 16 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a18 : X 18 ≤ ((8844 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 27 31 35 10036 8844 (X 17) (X 18) (h0 17) (h0 18) (by norm_num) (by norm_num) (a17)
      (hs 17 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a19 : X 19 ≤ ((7341 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 31 37 43 8844 7341 (X 18) (X 19) (h0 18) (h0 19) (by norm_num) (by norm_num) (a18)
      (hs 18 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a20 : X 20 ≤ ((5582 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 37 46 55 7341 5582 (X 19) (X 20) (h0 19) (h0 20) (by norm_num) (by norm_num) (a19)
      (hs 19 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a21 : X 21 ≤ ((3501 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 46 62 78 5582 3501 (X 20) (X 21) (h0 20) (h0 21) (by norm_num) (by norm_num) (a20)
      (hs 20 (by norm_num)) (by decide +kernel) (by decide +kernel)
  have a22 : X 22 ≤ ((911 : ℕ) : ℝ) / 10 ^ 7 :=
    frac_step_nat 62 124 186 3501 911 (X 21) (X 22) (h0 21) (h0 22) (by norm_num) (by norm_num) (a21)
      (hs 21 (by norm_num)) (by decide +kernel) (by decide +kernel)
  exact a22

/-- **The one-cube datum under the orbit bound with constant `2 · 10⁻³`.** Along an orbit `Y`
with `Y 0 ≤ 3.36 · 10⁻⁵` and total rise at most `2 · 10⁻³`, the chain `X` started at
`X 0 = Y n` reaches `X 22 ≤ 911 · 10⁻⁷`, and `ψ ≤ 2 X 22` gives `ψ < 1/4097`. -/
theorem orbit_datum_frac (Y X : ℕ → ℝ) (n : ℕ) (hY0 : Y 0 ≤ 336 / 10 ^ 7)
    (hA : ∑ i ∈ Finset.range n, max (Y (i + 1) - Y i) 0 ≤ 2 / 10 ^ 3)
    (hX0 : X 0 = Y n) (h0 : ∀ j, 0 ≤ X j)
    (hs : ∀ j < 22, (Real.exp (X (j + 1)) - 1) ^ (grid j) ≤
      (Real.exp (((2 * (grid (j + 1) : ℝ) - (grid j : ℝ)) / (grid j : ℝ)) ^ 3 * X j) - 1) ^
        (grid (j + 1)))
    (ψ : ℝ) (hψ : ψ ≤ 2 * X 22) :
    X 22 ≤ 911 / 10 ^ 7 ∧ ψ < 1 / 4097 := by
  have ht := telescope_pos Y n
  have hX : X 0 ≤ ((20336 : ℕ) : ℝ) / 10 ^ 7 := by
    rw [hX0]; push_cast; linarith
  have h := chain_two_thousandths X h0 hs hX
  push_cast at h
  refine ⟨h, ?_⟩
  have : (1822 / 10 ^ 7 : ℝ) < 1 / 4097 := by norm_num
  linarith

/-- The new constant is twelve times the constant of the orbit bound. -/
theorem constant_ratio : (12 : ℝ) * (1664 / 10 ^ 7) < 2 / 10 ^ 3 := by norm_num

end YangMills.FractionalSteps
