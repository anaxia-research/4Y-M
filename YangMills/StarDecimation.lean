import Mathlib

/-!
# The star decimation: the four quarters of the even stars and the constants of the certificates

The combinatorial and arithmetic steps of the certificates of the star decimation (Subsections
`qd:sec`, `sd:sec` and `dt2:sec`): an independent quarter of the even stars is integrated out
exactly, the decimated measure satisfies a generalised star condition, and the lattice gap, the
datum `M°`/`B°`, a one-level star condition and the uniform cube condition follow up to
`β_W = 3/8` (Wilson responses) and `β_W = 43/100` (responses on the sphere).

## The four quarters

A vertex `x` of the torus `(ℤ/L)⁴` is encoded as the natural number `Σ xᵢ Lⁱ < L⁴`, a direction
`σ < 8` has axis `σ % 4` and sign `+` for `σ < 4`. Two even vertices are adjacent when they are
opposite corners of a plaquette, `w = v + σ + τ` with `|σ| ≠ |τ|`. The even vertices split by
their parity patterns into the quarters `Q₀ = {0000, 1111}` (the integrated set `I`),
`Q₁ = {0011, 1100}`, `Q₂ = {0101, 1010}` and `Q₃ = {0110, 1001}`. On `(ℤ/4)⁴` and `(ℤ/6)⁴`:

* `link_one_even_end`: every link has exactly one even end point, so the stars at the even
  vertices partition the links;
* `quarter_sizes_four`: each quarter has `32` of the `128` even vertices of `(ℤ/4)⁴`;
* `quarter_independent_four`, `quarter_independent_six`: adjacent even vertices lie in different
  quarters, so each quarter is an independent set of stars (no plaquette has its two even corners
  in one quarter), Lemma `qd:lem:comb`(i);
* `neighbours_distinct_four`, `neighbours_distinct_six`: the `24` adjacent vertices `v + σ + τ`
  of an even vertex, one for each adjacent pair, are distinct;
* `eight_per_quarter_four`, `eight_per_quarter_six`: exactly `8` of them lie in each of the
  three other quarters (`|I_v| = 8`, Lemma `qd:lem:comb`(iv));
* `two_per_quarter_four`, `two_per_quarter_six`: each link of a star lies in six plaquettes with
  distinct opposite corners, exactly two towards each of the three other quarters; for a vertex
  of `S` this is the count `4 + 2` of Lemma `qd:lem:comb`(iii) and the two weak pairs at each
  direction of Lemma `qd:lem:comb`(ii).

## The constants

* `qd_constants`: `1 − Row ≥ 123/10⁴` from `Row ≤ 0.987616`, `ϖ = 123/(10⁴·10496) > 1.17·10⁻⁶`
  and the gap `123/(10⁴·1076004 e²) > 1.54·10⁻⁹` (Theorem `qd:thm:main`);
* `sd_constants`: the same at `43/100`, `2/5` and `3/8` with `Row ≤ 0.98893, 0.80826, 0.69210`,
  `ε = 11/10³, 19/100, 3/10`, the gaps `> 1.38·10⁻⁹, 2.38·10⁻⁸, 3.77·10⁻⁸`
  (Theorem `sd:thm:main`);
* `eps_one_exact`, `varpi_n_ge`: `λ_loc = (99/70)(105/586) = 297/1172` and
  `ε₁ = ε(1 − λ_loc)/(ε(1 − λ_loc) + 24) = 903/2344903 > 3.8509·10⁻⁴` with `ε = 387/31250`, and
  `ε₁(n−1)⁴/(n⁴⌈(n−1)⁴/2⌉) ≥ ε₁ n⁻⁴` (Theorem `dt2:thm:onelevel`);
* `uniform_poly`, `n_one_least`, `varpi_uniform`, `gap_uniform`: the polynomial inequality
  `(n−3)⁴ − a(n−3)³ − b((n−1)⁴ − (n−3)⁴) ≥ n⁴(1 − K/n)` with `K = 12 + a + 8b`, `n₁ = 517` is
  the least `n` with `1 − K/n ≥ 1/2` for `258 < K ≤ 258.151494`, `ε₁/517⁴ > 5.39·10⁻¹⁵`, and
  `(1 − K/517)/(e²(2 + 1/517)⁴·517) > 8.159·10⁻⁶` (Theorem `dt2:thm:uniform`);
* `log_63_32_gt`, `datum_gaps`: `log(63/32) > 0.6773`, so the transfer-matrix gaps
  `log(63/32)/T₀` exceed `4.08·10⁻⁵`, `3.45·10⁻⁵` and `1.689·10⁻³` at `T₀ = 16586`, `19629` and
  `401` (Corollary `dt2:cor:consequences` and Remark `dt2:rem:sphere`).

The response bounds, the exact-arithmetic values of `Row`, `Col`, `λ_d(q)`, `a` and the base scales
`T_*` (which involve `q^{T/2}` with `T` of order `10⁴`) are certified in the supplementary files and
are not formalised here.
-/

namespace YangMills.StarDecimation

/-! ## Vertices, directions and quarters -/

/-- The coordinate `i` of the vertex `x = Σ xⱼ Lʲ` of `(ℤ/L)⁴`. -/
def coord (L x i : ℕ) : ℕ := x / L ^ i % L

/-- The axis of the direction `σ < 8`. -/
def axis (σ : ℕ) : ℕ := σ % 4

/-- The neighbour `x ± e_{axis σ}` in `(ℤ/L)⁴`, with sign `+` for `σ < 4`. -/
def step (L x σ : ℕ) : ℕ :=
  x - coord L x (axis σ) * L ^ axis σ +
    (if σ < 4 then (coord L x (axis σ) + 1) % L else (coord L x (axis σ) + L - 1) % L) *
      L ^ axis σ

/-- The corner `v + σ + τ` opposite to `v` in the plaquette `p_{στ}` at `v`. -/
def adj (L v σ τ : ℕ) : ℕ := step L (step L v σ) τ

/-- `x` is even when its coordinates have even sum. -/
def IsEven (L x : ℕ) : Prop :=
  (coord L x 0 + coord L x 1 + coord L x 2 + coord L x 3) % 2 = 0

instance (L x : ℕ) : Decidable (IsEven L x) := by unfold IsEven; infer_instance

/-- The quarter of an even vertex: `0` if all four coordinates have the same parity, otherwise
`1`, `2` or `3` according as the second, third or fourth coordinate has the parity of the
first. -/
def quarter (L x : ℕ) : ℕ :=
  let p := fun i => coord L x i % 2
  if p 1 = p 0 ∧ p 2 = p 0 ∧ p 3 = p 0 then 0
  else if p 1 = p 0 then 1 else if p 2 = p 0 then 2 else 3

/-- The `24` adjacent pairs `{σ, τ}`, `σ < τ < 8`, `|σ| ≠ |τ|`. -/
def pairs : List (ℕ × ℕ) :=
  ((List.range 8).flatMap fun σ => (List.range 8).map fun τ => (σ, τ)).filter
    fun p => p.1 < p.2 ∧ axis p.1 ≠ axis p.2

theorem pairs_length : pairs.length = 24 := by decide

/-! ## The quarters on `(ℤ/4)⁴` and `(ℤ/6)⁴` -/

set_option maxRecDepth 100000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 512

/-- Every link `(y, y + e_μ)` of `(ℤ/L)⁴`, `L = 4, 6`, has exactly one even end point, so the
stars at the even vertices partition the links. -/
theorem link_one_even_end :
    (∀ y, y < 4 ^ 4 → ∀ μ, μ < 4 → (IsEven 4 y ↔ ¬ IsEven 4 (step 4 y μ))) ∧
      (∀ y, y < 6 ^ 4 → ∀ μ, μ < 4 → (IsEven 6 y ↔ ¬ IsEven 6 (step 6 y μ))) := by
  constructor <;> decide +kernel

/-- Each of the four quarters contains `32` of the `128` even vertices of `(ℤ/4)⁴`. -/
theorem quarter_sizes_four :
    ((List.range (4 ^ 4)).filter fun x => IsEven 4 x).length = 128 ∧
      ∀ q, q < 4 → ((List.range (4 ^ 4)).filter fun x => IsEven 4 x ∧ quarter 4 x = q).length
        = 32 := by
  constructor <;> decide +kernel

/-- Lemma `qd:lem:comb`(i) on `(ℤ/4)⁴`: opposite corners of a plaquette at an even vertex lie in
different quarters; each quarter is an independent set of stars. -/
theorem quarter_independent_four :
    ∀ v, v < 4 ^ 4 → IsEven 4 v → ∀ p ∈ pairs, quarter 4 (adj 4 v p.1 p.2) ≠ quarter 4 v ∧
      IsEven 4 (adj 4 v p.1 p.2) := by
  decide +kernel

/-- Lemma `qd:lem:comb`(i) on `(ℤ/6)⁴`. -/
theorem quarter_independent_six :
    ∀ v, v < 6 ^ 4 → IsEven 6 v → ∀ p ∈ pairs, quarter 6 (adj 6 v p.1 p.2) ≠ quarter 6 v ∧
      IsEven 6 (adj 6 v p.1 p.2) := by
  decide +kernel

/-- The `24` adjacent vertices of an even vertex of `(ℤ/4)⁴` are distinct. -/
theorem neighbours_distinct_four :
    ∀ v, v < 4 ^ 4 → IsEven 4 v → (pairs.map fun p => adj 4 v p.1 p.2).Nodup := by
  decide +kernel

/-- The `24` adjacent vertices of an even vertex of `(ℤ/6)⁴` are distinct. -/
theorem neighbours_distinct_six :
    ∀ v, v < 6 ^ 4 → IsEven 6 v → (pairs.map fun p => adj 6 v p.1 p.2).Nodup := by
  decide +kernel

/-- Exactly `8` adjacent vertices of an even vertex of `(ℤ/4)⁴` lie in each other quarter. -/
theorem eight_per_quarter_four :
    ∀ v, v < 4 ^ 4 → IsEven 4 v → ∀ q, q < 4 → q ≠ quarter 4 v →
      (pairs.filter fun p => quarter 4 (adj 4 v p.1 p.2) = q).length = 8 := by
  decide +kernel

/-- Exactly `8` adjacent vertices of an even vertex of `(ℤ/6)⁴` lie in each other quarter. -/
theorem eight_per_quarter_six :
    ∀ v, v < 6 ^ 4 → IsEven 6 v → ∀ q, q < 4 → q ≠ quarter 6 v →
      (pairs.filter fun p => quarter 6 (adj 6 v p.1 p.2) = q).length = 8 := by
  decide +kernel

/-- Each link `(v, σ)` of the star at an even vertex of `(ℤ/4)⁴` lies in the six plaquettes
`p_{στ}`, `|τ| ≠ |σ|`, whose opposite corners are distinct, and exactly two of them lie in each
of the three other quarters. -/
theorem two_per_quarter_four :
    (∀ v, v < 4 ^ 4 → IsEven 4 v → ∀ σ, σ < 8 →
      (((List.range 8).filter fun τ => axis τ ≠ axis σ).map fun τ => adj 4 v σ τ).Nodup) ∧
    (∀ v, v < 4 ^ 4 → IsEven 4 v → ∀ σ, σ < 8 → ∀ q, q < 4 → q ≠ quarter 4 v →
        ((List.range 8).filter fun τ => axis τ ≠ axis σ ∧ quarter 4 (adj 4 v σ τ) = q).length
          = 2) := by
  constructor <;> decide +kernel

/-- The same on `(ℤ/6)⁴`. -/
theorem two_per_quarter_six :
    (∀ v, v < 6 ^ 4 → IsEven 6 v → ∀ σ, σ < 8 →
      (((List.range 8).filter fun τ => axis τ ≠ axis σ).map fun τ => adj 6 v σ τ).Nodup) ∧
    (∀ v, v < 6 ^ 4 → IsEven 6 v → ∀ σ, σ < 8 → ∀ q, q < 4 → q ≠ quarter 6 v →
        ((List.range 8).filter fun τ => axis τ ≠ axis σ ∧ quarter 6 (adj 6 v σ τ) = q).length
          = 2) := by
  constructor <;> decide +kernel

/-! ## Real bounds for `e²` and `log (63/32)` -/

/-- `e² < 7.3890561`, from `e < 2.7182818286`. -/
theorem exp_two_lt : Real.exp 2 < 7.3890561 := by
  have h := Real.exp_one_lt_d9
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

/-- For `c > 0` and `c/7.3890561 > g`, also `c/e² > g`. -/
theorem div_exp_two_gt {c g : ℝ} (hc : 0 < c) (h : g < c / 7.3890561) : g < c / Real.exp 2 :=
  lt_of_lt_of_le h (div_le_div_of_nonneg_left hc.le (Real.exp_pos 2) exp_two_lt.le)

/-- `log (63/32) > 0.6773`, from the Taylor bound for `exp 0.6773` with eight terms. -/
theorem log_63_32_gt : (0.6773 : ℝ) < Real.log (63 / 32) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hx : |(0.6773 : ℝ)| ≤ 1 := by rw [abs_of_nonneg (by norm_num)]; norm_num
  have hb := Real.exp_bound hx (n := 8) (by norm_num)
  have hb' := (abs_sub_le_iff.1 hb).1
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.6773)] at hb'
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
    at hb'
  norm_num at hb'
  linarith

/-! ## The constants of the decimation certificates -/

/-- Theorem `qd:thm:main`: `Row ≤ 0.987616` leaves the margin `ε = 123/10⁴`; the cube constant
`ϖ = 123/(10⁴·10496)` exceeds `1.17·10⁻⁶` and the gap `123/(10⁴·1076004 e²)` exceeds
`1.54·10⁻⁹`. -/
theorem qd_constants :
    (∀ r : ℝ, r ≤ 0.987616 → (123 / 10 ^ 4 : ℝ) ≤ 1 - r) ∧
      (1.17e-6 : ℝ) < 123 / (10 ^ 4 * 10496) ∧
      (1.54e-9 : ℝ) < 123 / (10 ^ 4 * 1076004) / Real.exp 2 := by
  refine ⟨fun r hr => by linarith, by norm_num, div_exp_two_gt (by norm_num) (by norm_num)⟩

/-- Theorem `sd:thm:main` at `43/100`, `2/5` and `3/8`: the margins `11/10³`, `19/100`, `3/10`
below `Row ≤ 0.98893, 0.80826, 0.69210`, the cube constant `11/(10³·10496) > 1.04·10⁻⁶` and the
gaps `ε/(1076004 e²)` above `1.38·10⁻⁹`, `2.38·10⁻⁸` and `3.77·10⁻⁸`. -/
theorem sd_constants :
    (∀ r : ℝ, r ≤ 0.98893 → (11 / 10 ^ 3 : ℝ) ≤ 1 - r) ∧
      (∀ r : ℝ, r ≤ 0.80826 → (19 / 100 : ℝ) ≤ 1 - r) ∧
      (∀ r : ℝ, r ≤ 0.69210 → (3 / 10 : ℝ) ≤ 1 - r) ∧
      (1.04e-6 : ℝ) < 11 / (10 ^ 3 * 10496) ∧
      (1.38e-9 : ℝ) < 11 / (10 ^ 3 * 1076004) / Real.exp 2 ∧
      (2.38e-8 : ℝ) < 19 / (100 * 1076004) / Real.exp 2 ∧
      (3.77e-8 : ℝ) < 3 / (10 * 1076004) / Real.exp 2 := by
  refine ⟨fun r hr => by linarith, fun r hr => by linarith, fun r hr => by linarith,
    by norm_num, div_exp_two_gt (by norm_num) (by norm_num),
    div_exp_two_gt (by norm_num) (by norm_num), div_exp_two_gt (by norm_num) (by norm_num)⟩

/-- Theorem `dt2:thm:onelevel` at `3/8`: `λ_loc = rγ_c = (99/70)(105/586) = 297/1172`, the margin
`ε = 387/31250 = 1 − 0.987616`, and `ε₁ = ε(1 − λ_loc)/(ε(1 − λ_loc) + 24) = 903/2344903`, which
exceeds `3.8509·10⁻⁴`. -/
theorem eps_one_exact :
    (99 / 70 : ℚ) * (105 / 586) = 297 / 1172 ∧ (387 / 31250 : ℚ) = 1 - 0.987616 ∧
      (387 / 31250 : ℚ) * (1 - 297 / 1172) / ((387 / 31250) * (1 - 297 / 1172) + 24) =
        903 / 2344903 ∧
      (3.8509e-4 : ℚ) < 903 / 2344903 := by
  norm_num

/-- `ϖ_n = ε₁(n−1)⁴/(n⁴⌈(n−1)⁴/2⌉) ≥ ε₁ n⁻⁴` for `n ≥ 2` and `ε₁ ≥ 0`, with `⌈m/2⌉ = (m + 1)/2`
in natural numbers. -/
theorem varpi_n_ge (e : ℚ) (he : 0 ≤ e) (n : ℕ) (hn : 2 ≤ n) :
    e / (n : ℚ) ^ 4 ≤ e * ((n - 1) ^ 4 : ℕ) / ((n : ℚ) ^ 4 * (((n - 1) ^ 4 + 1) / 2 : ℕ)) := by
  set m := (n - 1) ^ 4 with hm
  have hm1 : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  have hc1 : 1 ≤ (m + 1) / 2 := by omega
  have hcm : (m + 1) / 2 ≤ m := by omega
  have hn0 : (0 : ℚ) < (n : ℚ) ^ 4 := by positivity
  have hc0 : (0 : ℚ) < (((m + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast hc1
  have hcmq : (((m + 1) / 2 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hcm
  rw [div_le_div_iff₀ hn0 (by positivity)]
  have : e * ((n : ℚ) ^ 4 * (((m + 1) / 2 : ℕ) : ℚ)) ≤ e * (m : ℚ) * (n : ℚ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left hcmq (mul_nonneg he hn0.le)
    nlinarith
  linarith

/-- Theorem `dt2:thm:uniform`(i), the polynomial step: for `a, b ≥ 0` and real `n`,
`(n−3)⁴ − a(n−3)³ − b((n−1)⁴ − (n−3)⁴) ≥ n⁴(1 − K/n)` with `K = 12 + a + 8b`, written as
`≥ n⁴ − K n³`. -/
theorem uniform_poly (a b n : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    n ^ 4 - (12 + a + 8 * b) * n ^ 3 ≤
      (n - 3) ^ 4 - a * (n - 3) ^ 3 - b * ((n - 1) ^ 4 - (n - 3) ^ 4) := by
  have h1 : (n - 3) ^ 4 - (n ^ 4 - 12 * n ^ 3) = 54 * n ^ 2 - 108 * n + 81 := by ring
  have h2 : (n - 1) ^ 4 - (n - 3) ^ 4 = 8 * n ^ 3 - (48 * n ^ 2 - 104 * n + 80) := by ring
  have h3 : 0 ≤ 54 * n ^ 2 - 108 * n + 81 := by nlinarith [sq_nonneg (n - 1)]
  have h4 : 0 ≤ 48 * n ^ 2 - 104 * n + 80 := by nlinarith [sq_nonneg (n - 13 / 12)]
  have h5 : (n - 3) ^ 3 ≤ n ^ 3 := by
    have : n ^ 3 - (n - 3) ^ 3 = 9 * (n - 3 / 2) ^ 2 + 27 / 4 := by ring
    nlinarith [sq_nonneg (n - 3 / 2)]
  have h6 : a * (n - 3) ^ 3 ≤ a * n ^ 3 := mul_le_mul_of_nonneg_left h5 ha
  rw [h2]
  nlinarith [mul_nonneg hb h4]

/-- Theorem `dt2:thm:uniform`(ii): for `258 < K ≤ 258.151494`, `1 − K/n ≥ 1/2` holds at
`n = 517` and fails at `n = 516`, so `n₁ = 517`. -/
theorem n_one_least (K : ℝ) (h0 : 258 < K) (h1 : K ≤ 258.151494) :
    (1 / 2 : ℝ) ≤ 1 - K / 517 ∧ 1 - K / 516 < 1 / 2 := by
  constructor
  · have : K / 517 ≤ 258.151494 / 517 := by gcongr
    have : (258.151494 : ℝ) / 517 ≤ 1 / 2 := by norm_num
    linarith
  · have : (258 : ℝ) / 516 < K / 516 := by gcongr
    have : (258 : ℝ) / 516 = 1 / 2 := by norm_num
    linarith

/-- Theorem `dt2:thm:uniform`(iii): `ϖ = ε₁/n₁⁴ = (903/2344903)/517⁴ > 5.39·10⁻¹⁵`. -/
theorem varpi_uniform : (5.39e-15 : ℚ) < 903 / 2344903 / 517 ^ 4 := by norm_num

/-- Theorem `dt2:thm:uniform`(iv) at `n = 517`: with `ϖ'₅₁₇ ≥ 1 − K/517` and
`K ≤ 258.151494`, the gap `ϖ'₅₁₇/(e²(2 + 1/517)⁴·517)` exceeds `8.159·10⁻⁶`. -/
theorem gap_uniform (K w : ℝ) (hK : K ≤ 258.151494) (hw : 1 - K / 517 ≤ w) :
    (8.159e-6 : ℝ) < w / (Real.exp 2 * (2 + 1 / 517) ^ 4 * 517) := by
  have hK' : (1 - 258.151494 / 517 : ℝ) ≤ w := by
    have : K / 517 ≤ 258.151494 / 517 := by gcongr
    linarith
  have hd : 0 < Real.exp 2 * (2 + 1 / 517 : ℝ) ^ 4 * 517 := by positivity
  have hd' : Real.exp 2 * (2 + 1 / 517 : ℝ) ^ 4 * 517 < 7.3890561 * (2 + 1 / 517) ^ 4 * 517 := by
    have := exp_two_lt
    have hp : (0 : ℝ) < (2 + 1 / 517) ^ 4 * 517 := by positivity
    nlinarith
  have hpos : (0 : ℝ) < 1 - 258.151494 / 517 := by norm_num
  calc (8.159e-6 : ℝ) < (1 - 258.151494 / 517) / (7.3890561 * (2 + 1 / 517) ^ 4 * 517) := by
        norm_num
    _ ≤ (1 - 258.151494 / 517) / (Real.exp 2 * (2 + 1 / 517) ^ 4 * 517) :=
        div_le_div_of_nonneg_left hpos.le hd hd'.le
    _ ≤ w / (Real.exp 2 * (2 + 1 / 517) ^ 4 * 517) := by gcongr

/-- Corollary `dt2:cor:consequences` and Remark `dt2:rem:sphere`: the transfer-matrix gaps
`log(63/32)/T₀` of periodic spatial cubes of side `n ≥ 2T₀` exceed `4.08·10⁻⁵` at `T₀ = 16586`
(`2T₀ = 33172`), `3.45·10⁻⁵` at `T₀ = 19629` (`2T₀ = 39258`) and `1.689·10⁻³` at `T₀ = 401`. -/
theorem datum_gaps :
    (4.08e-5 : ℝ) < Real.log (63 / 32) / 16586 ∧ (3.45e-5 : ℝ) < Real.log (63 / 32) / 19629 ∧
      (1.689e-3 : ℝ) < Real.log (63 / 32) / 401 ∧ 2 * 16586 = 33172 ∧ 2 * 19629 = 39258 := by
  have h := log_63_32_gt
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [lt_div_iff₀ (by norm_num)]; linarith

end YangMills.StarDecimation
