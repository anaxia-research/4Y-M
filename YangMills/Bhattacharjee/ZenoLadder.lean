import Mathlib

/-!
# Bhattacharjee's finite blow-up and the Zeno ladders

This module formalises the exact arithmetic behind the single-sheet rate of D. Bhattacharjee's
finite blow-up (reciprocal cancellation) and behind D. Bhattacharjee's Zeno ladders, for one sheet
and for every sheet number.

* **The single-sheet rate by finite blow-up** (Theorem 30.153, Corollary
  30.154, Remark 30.155). The certified rate is
  `μ_◇ = 1000000/189753 ∈ (5.27, 5.2701)` (`mu_diamond_lt`, `mu_diamond_gt`), below
  `μ♯ = 1000000/177187` (`mu_diamond_lt_mu_sharp`), with `3 < μ_◇⁴` (`three_lt_mu_diamond_pow_four`).
  The first-site constant is below `5334587/31250000 < 0.17071` (`C_diamond_lt`), so
  `4 C_◇ < 0.68284` (`four_C_diamond_lt`). For `1/5.898764 ≤ t ≤ 1/5.898763` (the value of `t` at
  `β_W = 2/3`), `μ_◇ t ∈ (0.89340, 0.89341)` (`rho_diamond_two_thirds`), and `μ_◇ t < μ♯ t` for
  `t > 0` (`rho_diamond_lt_rho`). The ladder bound at `2/3` is below `5.7233`
  (`B_diamond_value`, `B_diamond_two_thirds`). The intermediate certificates give the rates
  `5.62004`, `5.60002` and `5.58102` (`intermediate_rates`).
* **The single-sheet Zeno ladder with `μ♯`** (Theorem 30.116(iii), (iv)): the bound at
  `2/3` is below `32.70` (`B_sharp_two_thirds`), and the chains of cubes give
  `Σ_k 4 · 3^k t^(4k+6) = 4t⁶/(1 − 3t⁴)` for `3t⁴ < 1` (`chain_series`).
* **The geometric ladder** (Theorems 30.116, 30.145, 30.157,
  30.166(iv) and the corollaries on large components). For `0 ≤ R < 1`,
  `Σ_{n ≥ N} 4 C R^n = 4 C R^N/(1 − R)` (`ladder_tsum_tail`). Rungs `0 ≤ a_n ≤ 4 C R^n` are
  summable (`rungs_summable`), their tail from `N` on is at most `4 C R^N/(1 − R)`
  (`rungs_tail_le`), their sum from `n = 1` is at most `4 C R/(1 − R)` (`rungs_total_le`), at most
  `4 C` when `R ≤ 1/2` (`rungs_halving`), and every moment `Σ n^m a_n` is finite
  (`rungs_moments_summable`). With `R ≤ r < 1`, `4 C ≤ K` and `K/(1 − r) ≤ M` the tail is at most
  `M r^N` (`tail_le_of_bounds`).
* **The every-sheet ladders** (Theorems 30.145, 30.157, 30.166,
  Corollaries 30.146, 30.158, 30.167). At the three certified points
  `b₁ = 11/20, 223/400, 14/25`, with `y₁ = 140665, 142535, 143158` and `y₂ = 14416, 14804, 14935`
  (over `10⁶`): `1/y₁ < 7.10909, 7.01583, 6.98529` (`inv_y1_11_20`, `inv_y1_223_400`,
  `inv_y1_14_25`); `4 C < 3.3606, 3.6906, 3.6132` (`four_C_11_20`, `four_C_223_400`,
  `four_C_14_25`); the rational enclosures of `t(b₁)` and `ρ_{b₁}(2)` give
  `R = max(t/y₁, ρ(2)/y₂) < 0.999996, 0.999996, 0.999995` (`ratio_11_20`, `ratio_223_400`,
  `ratio_14_25`), with the finer bounds `t/y₁ < 0.9999954`, `ρ(2)/y₂ < 0.9999870` at `223/400`
  (`ratio_223_400_fine`); the tail constants `25, 26, 24` at `β₀` (`tail_const_11_20`,
  `tail_const_223_400`, `tail_const_14_25`, `tail_beta0_11_20`, `tail_beta0_223_400`,
  `tail_beta0_14_25`); the improvement factors `0.95618`, `0.98689` and `0.99565`
  (`improvement_11_20`, `improvement_223_400`, `improvement_14_25`, `max_ratio_le`,
  `ratio_improves_223_400`, `ratio_improves_14_25`); and the full chain at `14/25`
  (`every_sheet_14_25`).

The site inequalities (more than four million exact comparisons at each point), the first-site
constants, the Bessel enclosures of `t(b)` and `ρ_b(2)`, the link factors from Finner's inequality
and the telescoping lemmas are proved in the paper; the certificates are in the supplementary files.
They enter here only as hypotheses on real numbers.
* **Bhattacharjee's finite blow-up for pairs of sites** (Theorem 30.178, Corollary 30.179): the rate
  `μ_♠ = 1000000/190839 ∈ (5.24, 5.2401)` (`mu_spade_lt`, `mu_spade_gt`), below `μ_◇`
  (`mu_spade_lt_mu_diamond`), with `3 < μ_♠⁴`, `C_♠ ≤ 5917123/40000000 < 0.14793` and
  `4 C_♠ < 0.59172`; `μ_♠ t ∈ (0.88832, 0.88833)` at `2/3` and the series bound `4.7071` there.
* **The base of a site, the exact head and the tail from 28 plaquettes** (Theorems 30.187, 30.193,
  30.198, 30.201, 30.214, Proposition 30.209, Corollary 30.215, Lemma 30.217): the rate
  `μ_♣ = 1000000/192864 ∈ (5.185, 5.1851)` (`mu_club_lt`, `mu_club_gt`), below `μ_♠`
  (`mu_club_lt_mu_spade`), with `C_♣ < 0.18338` and `μ_♣ t ∈ (0.87899, 0.87900)` at `2/3`
  (`C_club_lt`, `rho_club_two_thirds`); the head constants `0.08623`, `5423/250000` at `5.2801`,
  `8993/10⁶` at `5.43476` and `97/8000` at `5.36948` (`C_heart_lt`, `mu_star_C_star`,
  `four_C_star_lt`, `mu_maltese_lt`, `mu_lozenge_lt`), the product comparison `1.2059`
  (`star_maltese_product`), the surfaces with `26` plaquettes (`surfaces_26`), the reduced
  constants `C − Σ_{n ≤ 26} D_n y^n` (`countedPart`, `C_red_lozenge_gt`, `C_red_maltese_gt`) and the
  root bound at a smaller activity, `Σ N_n s^n ≤ C (s/y)^K` (`series_le_root`).
-/

namespace YangMills.Bhattacharjee.ZenoLadder

/-! ### 1. The single-sheet rate by finite blow-up -/

/-- Theorem 30.153(iii): `μ_◇ = 1000000/189753 < 5.2701`. -/
theorem mu_diamond_lt : (1000000 / 189753 : ℚ) < 5.2701 := by norm_num

/-- The rate `μ_◇` exceeds `5.27`, so the four decimals of `5.2701` are needed. -/
theorem mu_diamond_gt : (5.27 : ℚ) < 1000000 / 189753 := by norm_num

/-- The rate of finite blow-up lies below `μ♯ = 1000000/177187` of Theorem 30.111. -/
theorem mu_diamond_lt_mu_sharp : (1000000 / 189753 : ℚ) < 1000000 / 177187 := by norm_num

/-- Corollary 30.154: the bracket `3^{1/4} ≤ λ ≤ μ_◇` is consistent, `3 < μ_◇⁴`. -/
theorem three_lt_mu_diamond_pow_four : (3 : ℚ) < (1000000 / 189753) ^ 4 := by norm_num

/-- Theorem 30.153(ii): the exact upper bound `5334587/31250000` of `C_◇` is below
`0.17071`. -/
theorem C_diamond_lt : (5334587 / 31250000 : ℚ) < 0.17071 := by norm_num

/-- Theorem 30.153(iii): `4 C_◇ < 0.68284` whenever `C_◇ < 0.17071`. -/
theorem four_C_diamond_lt (C : ℝ) (h : C < 0.17071) : 4 * C < 0.68284 := by linarith

/-- Remark 30.155(a): the intermediate certificates (classes only; with the designations
of kinds (a1), (a2); with the chains (a3)) give the rates `200000/35587 < 5.62004`,
`1000000/178571 < 5.60002` and `1000000/179179 < 5.58102`. -/
theorem intermediate_rates :
    (200000 / 35587 : ℚ) < 5.62004 ∧ (1000000 / 178571 : ℚ) < 5.60002 ∧
      (1000000 / 179179 : ℚ) < 5.58102 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Corollary 30.154(i): for `1/5.898764 ≤ t ≤ 1/5.898763`, the enclosure of `t(2/3)`,
the ratio `ρ_◇ = μ_◇ t` lies in `(0.89340, 0.89341)`. -/
theorem rho_diamond_two_thirds (t : ℝ) (h1 : 1 / 5.898764 ≤ t) (h2 : t ≤ 1 / 5.898763) :
    0.89340 < (1000000 / 189753 : ℝ) * t ∧ (1000000 / 189753 : ℝ) * t < 0.89341 := by
  constructor
  · calc (0.89340 : ℝ) < 1000000 / 189753 * (1 / 5.898764) := by norm_num
      _ ≤ 1000000 / 189753 * t := by gcongr
  · calc (1000000 / 189753 : ℝ) * t ≤ 1000000 / 189753 * (1 / 5.898763) := by gcongr
      _ < 0.89341 := by norm_num

/-- `ρ_◇ < ρ`: at every positive `t`, `μ_◇ t < μ♯ t`. -/
theorem rho_diamond_lt_rho (t : ℝ) (ht : 0 < t) :
    (1000000 / 189753 : ℝ) * t < 1000000 / 177187 * t := by
  have h : (1000000 / 189753 : ℝ) < 1000000 / 177187 := by norm_num
  exact mul_lt_mul_of_pos_right h ht

/-- Corollary 30.154(iii): `4 · (5334587/31250000) · 0.89341/0.10659 < 5.7233`. -/
theorem B_diamond_value : (4 * (5334587 / 31250000) * 0.89341 / 0.10659 : ℚ) < 5.7233 := by
  norm_num

/-- Corollary 30.154(iii): for `0 ≤ C ≤ 5334587/31250000` and `0 ≤ ρ < 0.89341`,
`4 C ρ/(1 − ρ) < 5.7233`; at `2/3` the single-sheet series is below `5.7233`. -/
theorem B_diamond_two_thirds (C ρ : ℝ) (hC : C ≤ 5334587 / 31250000) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 0.89341) : 4 * C * ρ / (1 - ρ) < 5.7233 := by
  have h1 : (0 : ℝ) < 1 - ρ := by linarith
  rw [div_lt_iff₀ h1]
  have h2 : C * ρ ≤ 5334587 / 31250000 * ρ := mul_le_mul_of_nonneg_right hC hρ0
  nlinarith

/-! ### 2. The single-sheet Zeno ladder with `μ♯` -/

/-- Theorem 30.116(iii): `4 · 0.36928 · 0.95677/0.04323 < 32.70`. -/
theorem B_sharp_two_thirds : (4 * 0.36928 * 0.95677 / 0.04323 : ℚ) < 32.70 := by norm_num

/-- Theorem 30.116(iv): the chains of cubes contribute
`Σ_{k ≥ 0} 4 · 3^k t^(4k+6) = 4 t⁶/(1 − 3t⁴)` when `3t⁴ < 1`. -/
theorem chain_series (t : ℝ) (h : 3 * t ^ 4 < 1) :
    ∑' k : ℕ, 4 * 3 ^ k * t ^ (4 * k + 6) = 4 * t ^ 6 / (1 - 3 * t ^ 4) := by
  have h0 : (0 : ℝ) ≤ 3 * t ^ 4 := by positivity
  have hfun : (fun k : ℕ => (4 : ℝ) * 3 ^ k * t ^ (4 * k + 6)) =
      fun k : ℕ => 4 * t ^ 6 * (3 * t ^ 4) ^ k := by
    funext k
    rw [mul_pow, ← pow_mul, pow_add]
    ring
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one h0 h, div_eq_mul_inv]

/-! ### 3. The geometric ladder -/

/-- The bounds `4 C R^n` are summable for `0 ≤ R < 1`. -/
theorem ladder_summable (C R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable (fun n : ℕ => 4 * C * R ^ n) :=
  (summable_geometric_of_lt_one hR0 hR1).mul_left (4 * C)

/-- The tail of the geometric ladder: `Σ_{n ≥ N} 4 C R^n = 4 C R^N/(1 − R)` for `0 ≤ R < 1`. -/
theorem ladder_tsum_tail (C R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1) (N : ℕ) :
    ∑' n : ℕ, 4 * C * R ^ (n + N) = 4 * C * R ^ N / (1 - R) := by
  have hfun : (fun n : ℕ => 4 * C * R ^ (n + N)) = fun n : ℕ => 4 * C * R ^ N * R ^ n := by
    funext n
    rw [pow_add]
    ring
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one hR0 hR1, div_eq_mul_inv]

/-- Rungs `0 ≤ a_n ≤ 4 C R^n` with `0 ≤ R < 1` are summable. -/
theorem rungs_summable {a : ℕ → ℝ} {C R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, a n ≤ 4 * C * R ^ n) : Summable a :=
  Summable.of_nonneg_of_le ha0 ha (ladder_summable C R hR0 hR1)

/-- The corollaries on large components: for rungs `0 ≤ a_n ≤ 4 C R^n` with `0 ≤ R < 1`,
`Σ_{n ≥ N} a_n ≤ 4 C R^N/(1 − R)`. -/
theorem rungs_tail_le {a : ℕ → ℝ} {C R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, a n ≤ 4 * C * R ^ n) (N : ℕ) :
    ∑' n : ℕ, a (n + N) ≤ 4 * C * R ^ N / (1 - R) := by
  have hs : Summable a := rungs_summable hR0 hR1 ha0 ha
  have hsN : Summable (fun n : ℕ => a (n + N)) := (summable_nat_add_iff N).2 hs
  have hgN : Summable (fun n : ℕ => 4 * C * R ^ (n + N)) :=
    (summable_nat_add_iff N).2 (ladder_summable C R hR0 hR1)
  rw [← ladder_tsum_tail C R hR0 hR1 N]
  exact hsN.tsum_le_tsum (fun n => ha (n + N)) hgN

/-- The ladder theorems (iv): `Σ_{n ≥ 1} a_n ≤ 4 C R/(1 − R)`. -/
theorem rungs_total_le {a : ℕ → ℝ} {C R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, a n ≤ 4 * C * R ^ n) :
    ∑' n : ℕ, a (n + 1) ≤ 4 * C * R / (1 - R) := by
  simpa using rungs_tail_le hR0 hR1 ha0 ha 1

/-- The halving rung (Theorem 30.116(ii), Corollary 30.154(ii)): if
`R ≤ 1/2`, then `Σ_{n ≥ 1} a_n ≤ 4 C`. -/
theorem rungs_halving {a : ℕ → ℝ} {C R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / 2)
    (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, a n ≤ 4 * C * R ^ n) :
    ∑' n : ℕ, a (n + 1) ≤ 4 * C := by
  have hR1 : R < 1 := by linarith
  have hC : 0 ≤ 4 * C := by simpa using (ha0 0).trans (ha 0)
  have h1 : (0 : ℝ) < 1 - R := by linarith
  refine (rungs_total_le hR0 hR1 ha0 ha).trans ?_
  rw [div_le_iff₀ h1]
  nlinarith

/-- The corollaries on large components: every moment `Σ n^m a_n` is finite. -/
theorem rungs_moments_summable {a : ℕ → ℝ} {C R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, a n ≤ 4 * C * R ^ n) (m : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ m * a n) := by
  have hn : ‖R‖ < 1 := by rwa [Real.norm_of_nonneg hR0]
  have hg : Summable (fun n : ℕ => 4 * C * ((n : ℝ) ^ m * R ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one m hn).mul_left (4 * C)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (ha0 n)) (fun n => ?_) hg
  calc (n : ℝ) ^ m * a n ≤ (n : ℝ) ^ m * (4 * C * R ^ n) :=
        mul_le_mul_of_nonneg_left (ha n) (by positivity)
    _ = 4 * C * ((n : ℝ) ^ m * R ^ n) := by ring

/-- The tail with rounded constants: if `0 ≤ R ≤ r < 1`, `4 C ≤ K` and `K/(1 − r) ≤ M`, then
`Σ_{n ≥ N} a_n ≤ M r^N`. -/
theorem tail_le_of_bounds {a : ℕ → ℝ} {C R r K M : ℝ} (hR0 : 0 ≤ R) (hRr : R ≤ r) (hr1 : r < 1)
    (hCK : 4 * C ≤ K) (hKM : K / (1 - r) ≤ M)
    (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, a n ≤ 4 * C * R ^ n) (N : ℕ) :
    ∑' n : ℕ, a (n + N) ≤ M * r ^ N := by
  have hR1 : R < 1 := lt_of_le_of_lt hRr hr1
  have hC : 0 ≤ 4 * C := by simpa using (ha0 0).trans (ha 0)
  have h1 : (0 : ℝ) < 1 - R := by linarith
  have h2 : (0 : ℝ) < 1 - r := by linarith
  have hpow : R ^ N ≤ r ^ N := pow_le_pow_left₀ hR0 hRr N
  have hrN : 0 ≤ r ^ N := pow_nonneg (hR0.trans hRr) N
  refine (rungs_tail_le hR0 hR1 ha0 ha N).trans ?_
  calc 4 * C * R ^ N / (1 - R) ≤ K * r ^ N / (1 - r) := by
        apply div_le_div₀ (mul_nonneg (hC.trans hCK) hrN) _ h2 (by linarith)
        exact mul_le_mul hCK hpow (pow_nonneg hR0 N) (hC.trans hCK)
    _ = K / (1 - r) * r ^ N := by ring
    _ ≤ M * r ^ N := mul_le_mul_of_nonneg_right hKM hrN

/-- The improvement of the ladder ratio: if `y₁ ≤ q z₁` and `y₂ ≤ q z₂`, then
`max(t/z₁, ρ/z₂) ≤ q · max(t/y₁, ρ/y₂)` for `t, ρ ≥ 0`. -/
theorem max_ratio_le (t ρ y₁ y₂ z₁ z₂ q : ℝ) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) (hy₁ : 0 < y₁)
    (hy₂ : 0 < y₂) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (h₁ : y₁ ≤ q * z₁) (h₂ : y₂ ≤ q * z₂) :
    max (t / z₁) (ρ / z₂) ≤ q * max (t / y₁) (ρ / y₂) := by
  have hq : 0 ≤ q := by
    by_contra hq
    have := mul_neg_of_neg_of_pos (not_le.mp hq) hz₁
    linarith
  have key : ∀ s y z : ℝ, 0 ≤ s → 0 < y → 0 < z → y ≤ q * z → s / z ≤ q * (s / y) := by
    intro s y z hs hy hz h
    rw [div_le_iff₀ hz]
    calc s = s / y * y := by field_simp
      _ ≤ s / y * (q * z) := mul_le_mul_of_nonneg_left h (div_nonneg hs hy.le)
      _ = q * (s / y) * z := by ring
  apply max_le
  · exact (key t y₁ z₁ ht hy₁ hz₁ h₁).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)
  · exact (key ρ y₂ z₂ hρ hy₂ hz₂ h₂).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)

/-! ### 4. The every-sheet ladder up to `11/20` -/

/-- Theorem 30.145: `1/y₁ = 10⁶/140665 < 7.10909`. -/
theorem inv_y1_11_20 : ((10 : ℚ) ^ 6 / 140665) < 7.10909 := by norm_num

/-- Theorem 30.145(ii): `4 C♮ < 3.3606` whenever `C♮ < 0.84014`. -/
theorem four_C_11_20 (C : ℝ) (h : C < 0.84014) : 4 * C < 3.3606 := by linarith

/-- Theorem 30.145(iii): from `t(11/20) < 0.1406643` and `ρ(2) < 0.0144155`,
`R♮(11/20) = max(t/y₁, ρ(2)/y₂) < 0.999996` with `y₁ = 140665/10⁶`, `y₂ = 14416/10⁶`. -/
theorem ratio_11_20 (t ρ : ℝ) (ht : t < 0.1406643) (hρ : ρ < 0.0144155) :
    max (t / (140665 / 10 ^ 6)) (ρ / (14416 / 10 ^ 6)) < 0.999996 := by
  apply max_lt
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Corollary 30.146: `3.3606/0.13568 < 25`. -/
theorem tail_const_11_20 : (3.3606 / 0.13568 : ℚ) < 25 := by norm_num

/-- Corollary 30.146: if `0 ≤ R♮(β₀) < 0.86432` and `C♮ < 0.84014`, then rungs
`0 ≤ a_n ≤ 4 C♮ R♮^n` have `Σ_{n ≥ N} a_n ≤ 25 · 0.86432^N`. -/
theorem tail_beta0_11_20 {a : ℕ → ℝ} {C R : ℝ} (hR0 : 0 ≤ R) (hR : R < 0.86432)
    (hC : C < 0.84014) (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, a n ≤ 4 * C * R ^ n) (N : ℕ) :
    ∑' n : ℕ, a (n + N) ≤ 25 * 0.86432 ^ N :=
  tail_le_of_bounds (K := 3.3606) hR0 hR.le (by norm_num) (by linarith) (by norm_num) ha0 ha N

/-- Remark 30.147(a): `(269/2000) · (10⁶/140665) ∈ (0.95617, 0.95618)`. -/
theorem improvement_11_20 :
    (0.95617 : ℚ) < 269 / 2000 * (10 ^ 6 / 140665) ∧ (269 / 2000 * (10 ^ 6 / 140665) : ℚ) < 0.95618 :=
  by constructor <;> norm_num

/-! ### 5. The every-sheet ladder up to `223/400` -/

/-- Theorem 30.157: `1/y₁ = 10⁶/142535 < 7.01583`. -/
theorem inv_y1_223_400 : ((10 : ℚ) ^ 6 / 142535) < 7.01583 := by norm_num

/-- Theorem 30.157(ii): `4 C♮ < 3.6906` whenever `C♮ < 0.92263`. -/
theorem four_C_223_400 (C : ℝ) (h : C < 0.92263) : 4 * C < 3.6906 := by linarith

/-- Theorem 30.157(iii): from `t(223/400) < 0.14253435` and `ρ(2) < 0.01480381`,
`R♮(223/400) = max(t/y₁, ρ(2)/y₂) < 0.999996` with `y₁ = 142535/10⁶`, `y₂ = 14804/10⁶`. -/
theorem ratio_223_400 (t ρ : ℝ) (ht : t < 0.14253435) (hρ : ρ < 0.01480381) :
    max (t / (142535 / 10 ^ 6)) (ρ / (14804 / 10 ^ 6)) < 0.999996 := by
  apply max_lt
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Theorem 30.157(iii), the bounds of its proof: from the finer enclosures
`t(223/400) < 0.1425343406` and `ρ(2) < 0.0148038063`, `t/y₁ < 0.9999954` and
`ρ(2)/y₂ < 0.9999870`. -/
theorem ratio_223_400_fine (t ρ : ℝ) (ht : t < 0.1425343406) (hρ : ρ < 0.0148038063) :
    t / (142535 / 10 ^ 6) < 0.9999954 ∧ ρ / (14804 / 10 ^ 6) < 0.9999870 := by
  constructor
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Corollary 30.158: `3.6906/0.14701 < 26`. -/
theorem tail_const_223_400 : (3.6906 / 0.14701 : ℚ) < 26 := by norm_num

/-- Corollary 30.158: if `0 ≤ R♮(β₀) < 0.85299` and `C♮ < 0.92263`, then rungs
`0 ≤ a_n ≤ 4 C♮ R♮^n` have `Σ_{n ≥ N} a_n ≤ 26 · 0.85299^N`. -/
theorem tail_beta0_223_400 {a : ℕ → ℝ} {C R : ℝ} (hR0 : 0 ≤ R) (hR : R < 0.85299)
    (hC : C < 0.92263) (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, a n ≤ 4 * C * R ^ n) (N : ℕ) :
    ∑' n : ℕ, a (n + N) ≤ 26 * 0.85299 ^ N :=
  tail_le_of_bounds (K := 3.6906) hR0 hR.le (by norm_num) (by linarith) (by norm_num) ha0 ha N

/-- Remark 30.159(a): `14416/14804 < 140665/142535 < 0.98689`. -/
theorem improvement_223_400 :
    (14416 / 14804 : ℚ) < 140665 / 142535 ∧ (140665 / 142535 : ℚ) < 0.98689 := by
  constructor <;> norm_num

/-- Remark 30.159(a): at every coupling the ratio of Theorem 30.157 is at
most `0.98689` times that of Theorem 30.145. -/
theorem ratio_improves_223_400 (t ρ : ℝ) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) :
    max (t / (142535 / 10 ^ 6)) (ρ / (14804 / 10 ^ 6)) ≤
      0.98689 * max (t / (140665 / 10 ^ 6)) (ρ / (14416 / 10 ^ 6)) :=
  max_ratio_le t ρ _ _ _ _ _ ht hρ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-! ### 6. The every-sheet ladder with finite blow-up up to `14/25` -/

/-- Theorem 30.166: `1/y₁ = 10⁶/143158 < 6.98529`. -/
theorem inv_y1_14_25 : ((10 : ℚ) ^ 6 / 143158) < 6.98529 := by norm_num

/-- The certified rates decrease along the three points: `10⁶/143158 < 10⁶/142535 < 10⁶/140665`. -/
theorem rates_decrease :
    ((10 : ℚ) ^ 6 / 143158) < 10 ^ 6 / 142535 ∧ ((10 : ℚ) ^ 6 / 142535) < 10 ^ 6 / 140665 := by
  constructor <;> norm_num

/-- Theorem 30.166(ii): `4 C♭♮ < 3.6132` whenever `C♭♮ < 0.90330`. -/
theorem four_C_14_25 (C : ℝ) (h : C < 0.90330) : 4 * C < 3.6132 := by linarith

/-- Theorem 30.166(iii): from `t(14/25) < 0.143157267` and `ρ(2) < 0.014934323`,
`t/y₁ < 0.9999949`, `ρ(2)/y₂ < 0.9999547` and
`R♭♮(14/25) = max(t/y₁, ρ(2)/y₂) < 0.999995`, with `y₁ = 143158/10⁶`, `y₂ = 14935/10⁶`. -/
theorem ratio_14_25 (t ρ : ℝ) (ht : t < 0.143157267) (hρ : ρ < 0.014934323) :
    t / (143158 / 10 ^ 6) < 0.9999949 ∧ ρ / (14935 / 10 ^ 6) < 0.9999547 ∧
      max (t / (143158 / 10 ^ 6)) (ρ / (14935 / 10 ^ 6)) < 0.999995 := by
  have h1 : t / (143158 / 10 ^ 6) < 0.9999949 := by
    rw [div_lt_iff₀ (by norm_num)]; linarith
  have h2 : ρ / (14935 / 10 ^ 6) < 0.9999547 := by
    rw [div_lt_iff₀ (by norm_num)]; linarith
  refine ⟨h1, h2, max_lt ?_ ?_⟩
  · linarith
  · linarith

/-- Corollary 30.167: `3.6132/0.15073 < 24`. -/
theorem tail_const_14_25 : (3.6132 / 0.15073 : ℚ) < 24 := by norm_num

/-- Corollary 30.167: if `0 ≤ R♭♮(β₀) < 0.84927` and `C♭♮ < 0.90330`, then rungs
`0 ≤ a_n ≤ 4 C♭♮ R♭♮^n` have `Σ_{n ≥ N} a_n ≤ 24 · 0.84927^N`. -/
theorem tail_beta0_14_25 {a : ℕ → ℝ} {C R : ℝ} (hR0 : 0 ≤ R) (hR : R < 0.84927)
    (hC : C < 0.90330) (ha0 : ∀ n, 0 ≤ a n) (ha : ∀ n, a n ≤ 4 * C * R ^ n) (N : ℕ) :
    ∑' n : ℕ, a (n + N) ≤ 24 * 0.84927 ^ N :=
  tail_le_of_bounds (K := 3.6132) hR0 hR.le (by norm_num) (by linarith) (by norm_num) ha0 ha N

/-- Remark 30.168(a): `142535/143158 < 0.99565` and `14804/14935 < 0.99565`. -/
theorem improvement_14_25 :
    (142535 / 143158 : ℚ) < 0.99565 ∧ (14804 / 14935 : ℚ) < 0.99565 := by
  constructor <;> norm_num

/-- Remark 30.168(a): at every coupling the ratio of Theorem 30.166 is at most
`0.99565` times that of Theorem 30.157. -/
theorem ratio_improves_14_25 (t ρ : ℝ) (ht : 0 ≤ t) (hρ : 0 ≤ ρ) :
    max (t / (143158 / 10 ^ 6)) (ρ / (14935 / 10 ^ 6)) ≤
      0.99565 * max (t / (142535 / 10 ^ 6)) (ρ / (14804 / 10 ^ 6)) :=
  max_ratio_le t ρ _ _ _ _ _ ht hρ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Theorem 30.166(iii), (iv) and Corollary 30.167 at `b = 14/25`: if
`0 ≤ t < 0.143157267`, `ρ(2) < 0.014934323`, `C♭♮ < 0.90330` and the rungs satisfy
`0 ≤ a_n ≤ 4 C♭♮ R^n` with `R = max(t/y₁, ρ(2)/y₂)`, then `R < 0.999995`, the rungs are summable
and `Σ_{n ≥ N} a_n ≤ 3.6132 R^N/(1 − R)`. -/
theorem every_sheet_14_25 {a : ℕ → ℝ} {t ρ C : ℝ} (ht0 : 0 ≤ t) (ht : t < 0.143157267)
    (hρ : ρ < 0.014934323) (hC : C < 0.90330) (ha0 : ∀ n, 0 ≤ a n)
    (ha : ∀ n, a n ≤ 4 * C * (max (t / (143158 / 10 ^ 6)) (ρ / (14935 / 10 ^ 6))) ^ n)
    (N : ℕ) :
    max (t / (143158 / 10 ^ 6)) (ρ / (14935 / 10 ^ 6)) < 0.999995 ∧ Summable a ∧
      ∑' n : ℕ, a (n + N) ≤
        3.6132 * (max (t / (143158 / 10 ^ 6)) (ρ / (14935 / 10 ^ 6))) ^ N /
          (1 - max (t / (143158 / 10 ^ 6)) (ρ / (14935 / 10 ^ 6))) := by
  set R := max (t / (143158 / 10 ^ 6)) (ρ / (14935 / 10 ^ 6)) with hRdef
  have hR : R < 0.999995 := (ratio_14_25 t ρ ht hρ).2.2
  have hR0 : 0 ≤ R := le_trans (div_nonneg ht0 (by norm_num)) (le_max_left _ _)
  have hR1 : R < 1 := by linarith
  have hCn : 0 ≤ 4 * C := by simpa using (ha0 0).trans (ha 0)
  refine ⟨hR, rungs_summable hR0 hR1 ha0 ha, (rungs_tail_le hR0 hR1 ha0 ha N).trans ?_⟩
  have h1 : (0 : ℝ) < 1 - R := by linarith
  apply div_le_div_of_nonneg_right _ h1.le
  exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hR0 N)

/-! ### 6. Bhattacharjee's finite blow-up for pairs of sites -/

/-- Theorem 30.178(iii): `μ_♠ = 1000000/190839 < 5.2401`. -/
theorem mu_spade_lt : (1000000 / 190839 : ℚ) < 5.2401 := by norm_num

/-- The rate `μ_♠` exceeds `5.24`, so the four decimals of `5.2401` are needed. -/
theorem mu_spade_gt : (5.24 : ℚ) < 1000000 / 190839 := by norm_num

/-- The rate for pairs of sites lies below the single-site rate `μ_◇` of Theorem 30.153. -/
theorem mu_spade_lt_mu_diamond : (1000000 / 190839 : ℚ) < 1000000 / 189753 := by norm_num

/-- Corollary 30.179: the bracket `3^{1/4} ≤ λ ≤ μ_♠` is consistent, `3 < μ_♠⁴`. -/
theorem three_lt_mu_spade_pow_four : (3 : ℚ) < (1000000 / 190839) ^ 4 := by norm_num

/-- Theorem 30.178(ii): the exact upper bound `5917123/40000000` of `C_♠` is below `0.14793`. -/
theorem C_spade_lt : (5917123 / 40000000 : ℚ) < 0.14793 := by norm_num

/-- Theorem 30.178(iii): `4 C_♠ < 0.59172` whenever `C_♠ < 0.14793`. -/
theorem four_C_spade_lt (C : ℝ) (h : C < 0.14793) : 4 * C < 0.59172 := by linarith

/-- Corollary 30.179: for `1/5.898764 ≤ t ≤ 1/5.898763`, the enclosure of `t(2/3)`, the ratio
`μ_♠ t` lies in `(0.88832, 0.88833)`. -/
theorem rho_spade_two_thirds (t : ℝ) (h1 : 1 / 5.898764 ≤ t) (h2 : t ≤ 1 / 5.898763) :
    0.88832 < (1000000 / 190839 : ℝ) * t ∧ (1000000 / 190839 : ℝ) * t < 0.88833 := by
  constructor
  · calc (0.88832 : ℝ) < 1000000 / 190839 * (1 / 5.898764) := by norm_num
      _ ≤ 1000000 / 190839 * t := by gcongr
  · calc (1000000 / 190839 : ℝ) * t ≤ 1000000 / 190839 * (1 / 5.898763) := by gcongr
      _ < 0.88833 := by norm_num

/-- Corollary 30.179: `4 · (5917123/40000000) · 0.88833/0.11167 < 4.7071`, the bound on the
single-sheet series at `2/3`. -/
theorem B_spade_value : (4 * (5917123 / 40000000) * 0.88833 / 0.11167 : ℚ) < 4.7071 := by
  norm_num

/-! ### 7. The base of a site, the exact head and the tail from 28 plaquettes -/

/-- Theorem 30.187: `μ_♣ = 1000000/192864 < 5.1851`. -/
theorem mu_club_lt : (1000000 / 192864 : ℚ) < 5.1851 := by norm_num

/-- The rate `μ_♣` exceeds `5.185`, so the four decimals of `5.1851` are needed. -/
theorem mu_club_gt : (5.185 : ℚ) < 1000000 / 192864 := by norm_num

/-- The rate of the label rules by the base of a site lies below the rate `μ_♠` of Theorem 30.178. -/
theorem mu_club_lt_mu_spade : (1000000 / 192864 : ℚ) < 1000000 / 190839 := by norm_num

/-- Theorem 30.187: the exact upper bound `2292177/12500000` of `C_♣` is below `0.18338`. -/
theorem C_club_lt : (2292177 / 12500000 : ℚ) < 0.18338 := by norm_num

/-- Corollary 30.188: for `1/5.898764 ≤ t ≤ 1/5.898763` the ratio `μ_♣ t` lies in
`(0.87899, 0.87900)`. -/
theorem rho_club_two_thirds (t : ℝ) (h1 : 1 / 5.898764 ≤ t) (h2 : t ≤ 1 / 5.898763) :
    0.87899 < (1000000 / 192864 : ℝ) * t ∧ (1000000 / 192864 : ℝ) * t < 0.87900 := by
  constructor
  · calc (0.87899 : ℝ) < 1000000 / 192864 * (1 / 5.898764) := by norm_num
      _ ≤ 1000000 / 192864 * t := by gcongr
  · calc (1000000 / 192864 : ℝ) * t ≤ 1000000 / 192864 * (1 / 5.898763) := by gcongr
      _ < 0.87900 := by norm_num

/-- Theorem 30.193: the head constant `43111/500000` is below `0.08623`. -/
theorem C_heart_lt : (43111 / 500000 : ℚ) < 0.08623 := by norm_num

/-- Theorem 30.198: `μ_★ = 1000000/189393 < 5.2801` and `C_★ = 5423/250000 < 0.021693`. -/
theorem mu_star_C_star : (1000000 / 189393 : ℚ) < 5.2801 ∧ (5423 / 250000 : ℚ) < 0.021693 := by
  norm_num

/-- Theorem 30.198(iii): `4 C_★ < 0.08677` whenever `C_★ ≤ 5423/250000`. -/
theorem four_C_star_lt (C : ℝ) (h : C ≤ 5423 / 250000) : 4 * C < 0.08677 := by linarith

/-- Theorem 30.201: `μ_✠ = 1000000/184001 < 5.43476`, and `4 C_✠ = 0.035972`. -/
theorem mu_maltese_lt : (1000000 / 184001 : ℚ) < 5.43476 ∧ 4 * (8993 / 1000000 : ℚ) = 0.035972 := by
  norm_num

/-- Remark 30.203: the product `C μ^24` of the pair of Theorem 30.198 exceeds that of the pair of
Theorem 30.201 by a factor larger than `1.2059`. -/
theorem star_maltese_product :
    (1.2059 : ℚ) * ((8993 / 1000000) * (1000000 / 184001) ^ 24) <
      (5423 / 250000) * (1000000 / 189393) ^ 24 := by
  norm_num

/-- Theorem 30.214: `μ_♦ = 500000/93119 < 5.36948`. -/
theorem mu_lozenge_lt : (500000 / 93119 : ℚ) < 5.36948 := by norm_num

/-- Proposition 30.209: the polymers with `26` plaquettes that are surfaces, `D_26 − D^ns_26`, number
`13722540`. -/
theorem surfaces_26 : (295728524 : ℤ) - 282005984 = 13722540 := by norm_num

/-- The counted part `Σ_{n ≤ 26} D_n y^n` of the root sum at `y`, with the exact values `D_n` of
Propositions 30.88 and 30.209. -/
def countedPart (y : ℚ) : ℚ :=
  4 * y ^ 6 + 60 * y ^ 10 + 560 * y ^ 12 + 1092 * y ^ 14 + 21160 * y ^ 16 + 126996 * y ^ 18 +
    659200 * y ^ 20 + 6922256 * y ^ 22 + 41238368 * y ^ 24 + 295728524 * y ^ 26

/-- Corollary 30.215: for the pair of Theorem 30.214, `C_red = C − Σ_{n ≤ 26} D_n y^n > 0.0119539`. -/
theorem C_red_lozenge_gt : (0.0119539 : ℚ) < 97 / 8000 - countedPart (93119 / 500000) := by
  unfold countedPart; norm_num

/-- For the pair of Theorem 30.201, `C − Σ_{n ≤ 26} D_n y^n > 0.0088341`. -/
theorem C_red_maltese_gt : (0.0088341 : ℚ) < 8993 / 1000000 - countedPart (184001 / 1000000) := by
  unfold countedPart; norm_num

/-- Lemma 30.217 (the root bound at a smaller activity): if `N_n ≥ 0` vanishes for `n < K` and
`Σ N_n y^n ≤ C`, then for `0 ≤ s ≤ y` the series `Σ N_n s^n` converges and is at most `C (s/y)^K`. -/
theorem series_le_root {N : ℕ → ℝ} {y s C : ℝ} (K : ℕ) (hN0 : ∀ n, 0 ≤ N n)
    (hsmall : ∀ n, n < K → N n = 0) (hy : 0 < y) (hs0 : 0 ≤ s) (hsy : s ≤ y)
    (hsum : Summable (fun n => N n * y ^ n)) (hC : ∑' n, N n * y ^ n ≤ C) :
    Summable (fun n => N n * s ^ n) ∧ ∑' n, N n * s ^ n ≤ C * (s / y) ^ K := by
  have hq0 : 0 ≤ s / y := div_nonneg hs0 hy.le
  have hq1 : s / y ≤ 1 := (div_le_one hy).2 hsy
  have key : ∀ n, N n * s ^ n ≤ (s / y) ^ K * (N n * y ^ n) := by
    intro n
    by_cases h : n < K
    · simp [hsmall n h]
    · have h : K ≤ n := not_lt.mp h
      have hsn : s ^ n = (s / y) ^ n * y ^ n := by
        rw [div_pow, div_mul_cancel₀]; exact pow_ne_zero _ hy.ne'
      have hp : (s / y) ^ n ≤ (s / y) ^ K := pow_le_pow_of_le_one hq0 hq1 h
      have hNy : 0 ≤ N n * y ^ n := mul_nonneg (hN0 n) (pow_nonneg hy.le n)
      calc N n * s ^ n = (s / y) ^ n * (N n * y ^ n) := by rw [hsn]; ring
        _ ≤ (s / y) ^ K * (N n * y ^ n) := mul_le_mul_of_nonneg_right hp hNy
  have hnn : ∀ n, 0 ≤ N n * s ^ n := fun n => mul_nonneg (hN0 n) (pow_nonneg hs0 n)
  have hs : Summable (fun n => N n * s ^ n) := Summable.of_nonneg_of_le hnn key (hsum.mul_left _)
  refine ⟨hs, ?_⟩
  calc ∑' n, N n * s ^ n ≤ ∑' n, (s / y) ^ K * (N n * y ^ n) :=
        hs.tsum_le_tsum key (hsum.mul_left _)
    _ = (s / y) ^ K * ∑' n, N n * y ^ n := tsum_mul_left
    _ ≤ (s / y) ^ K * C := mul_le_mul_of_nonneg_left hC (pow_nonneg hq0 K)
    _ = C * (s / y) ^ K := by ring

end YangMills.Bhattacharjee.ZenoLadder
