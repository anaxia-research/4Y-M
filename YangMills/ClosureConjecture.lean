import Mathlib

/-!
# Level matching and the closure conjecture

Finite algebra and arithmetic of the appendix "Level matching and the closure conjecture"
(Appendix R) of the paper. Eigenvalue lists are taken finite (padded with zeros), which is
the case of the transfer matrices of a finite cube after the levels with `μₖ = 0` are dropped.
The operator-theoretic steps (the diagonalisation of the free transfer matrix in Lemma R.6,
the growth comparison of Theorem R.8(iii), the blocking isometry of Theorem R.8(v) and the
continuity argument of Theorem R.11) are proved in the paper and are not formalised here.

* `Matched` : Definition R.1, matching with a remainder, for finite eigenvalue lists.
* `matched_trace` : Lemma R.2(a), `Tr A^{2m} ≤ e^ε Tr B^m`.
* `matched_counts` : Lemma R.2(b), the forward direction (level counts).
* `matched_of_ladder`, `matched_of_vacuum` : Lemma R.2(c), both parts.
* `refinement_of_matched` : Theorem R.4(b), matching gives the refinement inequality.
* `closure_of_small_pressure` : Theorem R.4(d), small pressure gives the matching.
* `telescope`, `budget_sum`, `closure_chain_pressure` : Theorem R.4(c), the telescoped bound
  `X(T∗ 2ⁿ; β) ≤ 3.38·10⁻⁵ < 1/28684`.
* `long_base_box`, `closure_chain_pressure_long` : the closure chain on the base box `2ᵏ T∗`.
* `remark_R5_traces`, `remark_R5_not_all_matched`, `remark_R5_remainder` : Remark R.5.
* `lambda0_gt`, `lambda0_lt`, `lambda0_eq_two_arsinh`, `lambda0_half`, `exp_lambda0` :
  `Λ₀ = 2 log(2 + √3) = 2 arsinh √3 = 4 arsinh(1/√2) ∈ (2.6339, 2.634)`, `e^{Λ₀} = 7 + 4√3`.
* `sin_half_sq_le`, `khat2_refine`, `arsinh_two_mul_le`, `omega_refine` : Lemma R.7(a).
* `added_component`, `khat2_added`, `omega_added` : Lemma R.7(b).
* `neg_log_one_sub_le`, `added_modes_sum`, `remainder_le_bound` : the bound
  `D_T ≤ 56 T³ e^{-Λ₀T}/(1 - e^{-Λ₀T})` of Theorem R.8(i) from Lemma R.7(b).
* `omega_zero`, `lowest_level_sharp`, `below_cutoff_iff` : Theorem R.8(iv).
* `growth`, `remainder_lt`, `free_fields_close`, `remainder_sum` : on the boxes of
  Conjecture R.3, `D_{S_j} < 10⁻¹¹⁴⁶·2⁻ʲ < e_j`, and `Σ_j D_{S_j} < 10⁻¹¹⁰⁰`.
* `arsinh_inv32`, `omega_ge_of_mass`, `pressure_tail`, `level_gt_forty`, `exp_sub_one_small`,
  `free_closure_scheme`, `free_closure_level` : the constants of Corollary R.9.
* `log_eight_div_gt`, `twisted_free_energy_lb`, `z2_no_closure` : Theorem R.11, the bound
  `F_tw ≥ log(8/1.007) > 2.072` and the contradiction with a total budget below `2.07`.

The certified row behind Theorem R.4(d) (`X(2024; b) < 10⁻⁷` for `1/3 < b ≤ 0.34658`, the
column `J = 0` of the third table) is `combrow0` in `CombinedFlow.lean`.
-/

set_option exponentiation.threshold 2000

namespace YangMills.ClosureConjecture

open Finset

/-! ## Two exponential bounds -/

/-- `e^{k + x} ≤ 2.7182818286^k (Σ_{m<n} x^m/m! + x^n (n+1)/(n! n))` for `0 ≤ x ≤ 1`. -/
theorem exp_split_upper (y : ℝ) (k : ℕ) (x : ℝ) (hy : y = k + x) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (n : ℕ) (hn : 0 < n) :
    Real.exp y ≤ 2.7182818286 ^ k *
      ((∑ m ∈ range n, x ^ m / m.factorial) + x ^ n * (n + 1) / (n.factorial * n)) := by
  rw [hy, Real.exp_add, show ((k : ℕ) : ℝ) = (k : ℕ) * 1 by ring, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le k)
    (Real.exp_bound' h0 h1 hn) (Real.exp_pos _).le (by positivity)

/-- Upper bound for `e^y` in the form used below. -/
theorem exp_lt_of_split (y : ℝ) (k : ℕ) (x : ℝ) (hy : y = k + x) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (n : ℕ) (hn : 0 < n) (C : ℝ)
    (hC : 2.7182818286 ^ k *
      ((∑ m ∈ range n, x ^ m / m.factorial) + x ^ n * (n + 1) / (n.factorial * n)) < C) :
    Real.exp y < C :=
  lt_of_le_of_lt (exp_split_upper y k x hy h0 h1 n hn) hC

/-- Lower bound for `e^y`: `2.7182818283^k Σ_{m<n} x^m/m! ≤ e^{k + x}` for `x ≥ 0`. -/
theorem exp_split_lower (y : ℝ) (k : ℕ) (x : ℝ) (hy : y = k + x) (h0 : 0 ≤ x) (n : ℕ) (C : ℝ)
    (hC : C < 2.7182818283 ^ k * ∑ m ∈ range n, x ^ m / m.factorial) : C < Real.exp y := by
  refine lt_of_lt_of_le hC ?_
  rw [hy, Real.exp_add, show ((k : ℕ) : ℝ) = (k : ℕ) * 1 by ring, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k)
    (Real.sum_le_exp_of_nonneg h0 n)
    (Finset.sum_nonneg (fun m _ => div_nonneg (pow_nonneg h0 m) (Nat.cast_nonneg _)))
    (by positivity)

/-! ## Matched levels: Definition R.1 and Lemma R.2 -/

/-- Definition R.1 for finite eigenvalue lists `a` (of `A`) and `b` (of `B`): there are a set
`S` and a map `σ`, injective on `S`, with `a_k² ≤ b_{σ(k)}` on `S` (M1), and the levels set
aside weigh at most `(e^ε - 1) Tr B^m` at time `2m` (M2). -/
def Matched {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (a : ι → ℝ) (b : κ → ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ (S : Finset ι) (σ : ι → κ), Set.InjOn σ S ∧ (∀ k ∈ S, a k ^ 2 ≤ b (σ k)) ∧
    ∑ k ∈ Sᶜ, a k ^ (2 * m) ≤ (Real.exp ε - 1) * ∑ i, b i ^ m

/-- Lemma R.2(a): matched levels give `Tr A^{2m} ≤ e^ε Tr B^m`. -/
theorem matched_trace {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {a : ι → ℝ} {b : κ → ℝ} (hb : ∀ i, 0 ≤ b i) {m : ℕ} {ε : ℝ} (h : Matched a b m ε) :
    ∑ k, a k ^ (2 * m) ≤ Real.exp ε * ∑ i, b i ^ m := by
  classical
  obtain ⟨S, σ, hσ, hM1, hM2⟩ := h
  have h1 : ∑ k ∈ S, a k ^ (2 * m) ≤ ∑ i, b i ^ m := by
    calc ∑ k ∈ S, a k ^ (2 * m) ≤ ∑ k ∈ S, b (σ k) ^ m := by
          apply Finset.sum_le_sum
          intro k hk
          rw [pow_mul]
          exact pow_le_pow_left₀ (sq_nonneg _) (hM1 k hk) m
      _ = ∑ i ∈ S.image σ, b i ^ m := (Finset.sum_image (f := fun i => b i ^ m) hσ).symm
      _ ≤ ∑ i, b i ^ m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun i _ _ => pow_nonneg (hb i) m)
  have h2 := Finset.sum_add_sum_compl S (fun k => a k ^ (2 * m))
  linarith

/-- Lemma R.2(b), forward direction: under (M1), for every threshold `s` the retained levels
with `a_k² ≥ s` are no more numerous than the levels of `B` with `b_i ≥ s`. -/
theorem matched_counts {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (S : Finset ι) (σ : ι → κ) (hσ : Set.InjOn σ S) (hM1 : ∀ k ∈ S, a k ^ 2 ≤ b (σ k))
    (s : ℝ) :
    (S.filter (fun k => s ≤ a k ^ 2)).card ≤ (Finset.univ.filter (fun i => s ≤ b i)).card := by
  classical
  apply Finset.card_le_card_of_injOn σ
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact le_trans hk.2 (hM1 k hk.1)
  · exact hσ.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))

/-- Lemma R.2(c), first part: the full ladder `a_k² ≤ b_k` gives the matching with
remainder `0`. -/
theorem matched_of_ladder {n : ℕ} (a b : Fin n → ℝ) (h : ∀ k, a k ^ 2 ≤ b k) (m : ℕ) :
    Matched a b m 0 := by
  refine ⟨Finset.univ, id, Set.injOn_id _, fun k _ => h k, ?_⟩
  simp

/-- Lemma R.2(c), second part: if `1` is an eigenvalue of both and `Tr A^{2m} ≤ e^ε`, the
vacuum alone gives the matching with remainder `ε`. -/
theorem matched_of_vacuum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (a : ι → ℝ) (b : κ → ℝ) (hb : ∀ i, 0 ≤ b i) (k₀ : ι) (i₀ : κ) (ha₀ : a k₀ = 1)
    (hb₀ : b i₀ = 1) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (htr : ∑ k, a k ^ (2 * m) ≤ Real.exp ε) :
    Matched a b m ε := by
  refine ⟨{k₀}, fun _ => i₀, ?_, ?_, ?_⟩
  · intro x hx y hy _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    rw [hx, hy]
  · intro k hk
    rw [Finset.mem_singleton.mp hk, ha₀, hb₀]
    norm_num
  · have hsplit := Finset.sum_add_sum_compl {k₀} (fun k => a k ^ (2 * m))
    rw [Finset.sum_singleton, ha₀, one_pow] at hsplit
    have hB : 1 ≤ ∑ i, b i ^ m := by
      have := Finset.single_le_sum (f := fun i => b i ^ m) (fun i _ => pow_nonneg (hb i) m)
        (Finset.mem_univ i₀)
      simpa [hb₀] using this
    have he : 0 ≤ Real.exp ε - 1 := by linarith [Real.add_one_le_exp ε]
    nlinarith [mul_nonneg he (sub_nonneg.mpr hB)]

/-! ## The closure chain: Theorem R.4 -/

/-- Theorem R.4(b): if `Tr A^{2m} = e^{X₁}`, `Tr B^m = e^{X₂}` and `A` is matched into `B`
with remainder `ε`, then `X₁ ≤ X₂ + ε`. -/
theorem refinement_of_matched {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {a : ι → ℝ} {b : κ → ℝ} (hb : ∀ i, 0 ≤ b i) {m : ℕ} {ε : ℝ} (h : Matched a b m ε)
    (X₁ X₂ : ℝ) (h1 : ∑ k, a k ^ (2 * m) = Real.exp X₁) (h2 : ∑ i, b i ^ m = Real.exp X₂) :
    X₁ ≤ X₂ + ε := by
  have := matched_trace hb h
  rw [h1, h2, ← Real.exp_add] at this
  have := Real.exp_le_exp.mp this
  linarith

/-- Theorem R.4(d): a pressure `X ≤ ε` of the fine cube gives the matching with remainder
`ε`, the vacuum of each cube being the eigenvalue `1`. -/
theorem closure_of_small_pressure {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (a : ι → ℝ) (b : κ → ℝ) (hb : ∀ i, 0 ≤ b i) (k₀ : ι) (i₀ : κ) (ha₀ : a k₀ = 1)
    (hb₀ : b i₀ = 1) (m : ℕ) (X ε : ℝ) (hε : 0 ≤ ε)
    (htr : ∑ k, a k ^ (2 * m) = Real.exp X) (hX : X ≤ ε) : Matched a b m ε :=
  matched_of_vacuum a b hb k₀ i₀ ha₀ hb₀ m ε hε (by rw [htr]; exact Real.exp_le_exp.mpr hX)

/-- The telescoping step of Theorems R.4(c) and R.11(a): `n` inequalities
`X_k ≤ X_{k+1} + e_{n-1-k}` give `X_0 ≤ X_n + Σ_{j<n} e_j`. -/
theorem telescope (X e : ℕ → ℝ) (n : ℕ) (h : ∀ k < n, X k ≤ X (k + 1) + e (n - 1 - k)) :
    X 0 ≤ X n + ∑ j ∈ range n, e j := by
  have key : ∀ i ≤ n, X (n - i) ≤ X n + ∑ j ∈ range i, e j := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hk := h (n - (i + 1)) (by omega)
      have e1 : n - (i + 1) + 1 = n - i := by omega
      have e2 : n - 1 - (n - (i + 1)) = i := by omega
      rw [e1, e2] at hk
      rw [Finset.sum_range_succ]
      have := ih (by omega)
      linarith
  simpa using key n le_rfl

/-- The budgets of Conjecture R.3: `e_j = 10⁻⁷ 2⁻ʲ`. -/
noncomputable def ej (j : ℕ) : ℝ := (1 / 2) ^ j / 10 ^ 7

/-- `Σ_{j<n} e_j ≤ 2·10⁻⁷`. -/
theorem budget_sum (n : ℕ) : ∑ j ∈ range n, ej j ≤ 2 / 10 ^ 7 := by
  unfold ej
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (sum_geometric_two_le n) (by norm_num)

/-- Theorem R.4(c), arithmetic: the telescoped refinement inequalities along the orbit and
`X(T∗; βₙ) ≤ 3.36·10⁻⁵` give `X(T∗ 2ⁿ; β) ≤ 3.38·10⁻⁵ < 1/28684`. -/
theorem closure_chain_pressure (X : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, X k ≤ X (k + 1) + ej (n - 1 - k)) (hbase : X n ≤ 336 / 10 ^ 7) :
    X 0 ≤ 338 / 10 ^ 7 ∧ (338 / 10 ^ 7 : ℝ) < 1 / 28684 := by
  have ht := telescope X ej n h
  have hs := budget_sum n
  refine ⟨by linarith, by norm_num⟩

/-- Longer base boxes: `2⁹ T∗ = 518144` and the factor `2⁹ = 512` in the time scale. -/
theorem long_base_box : 2 ^ 9 * 1012 = 518144 ∧ 2 ^ 9 * 2024 = 512 * 2024 := by norm_num

/-- Closure with the base box `2ᵏ T∗`, `k ≥ 1`, arithmetic: the telescoped refinement
inequalities and the base bound `X(2ᵏT∗; βₙ) < 10⁻⁷ 2^{1-k}` give `X(2ᵏ T∗ 2ⁿ; β) < 3·10⁻⁷`,
below `1/28684`. -/
theorem closure_chain_pressure_long (k : ℕ) (X : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, X i ≤ X (i + 1) + ej (n - 1 - i))
    (hbase : X n < (1 / 2) ^ (k - 1) / 10 ^ 7) :
    X 0 < 3 / 10 ^ 7 ∧ (3 / 10 ^ 7 : ℝ) < 1 / 28684 := by
  have ht := telescope X ej n h
  have hs := budget_sum n
  have hk : (1 / 2 : ℝ) ^ (k - 1) / 10 ^ 7 ≤ 1 / 10 ^ 7 :=
    div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
  exact ⟨by linarith, by norm_num⟩

/-! ## Remark R.5 -/

/-- Remark R.5: `Tr A² = 1 + 1/2 = 1.5 < 1.8 = Tr B` for the eigenvalues `1, 2^{-1/2}` of `A`
and `1, 0.4, 0.4` of `B`. -/
theorem remark_R5_traces : (1 : ℝ) ^ 2 + (1 / 2 : ℝ) < 1 + 0.4 + 0.4 := by norm_num

/-- Remark R.5: the squares `1, 1/2` of the eigenvalues of `A` cannot both be matched into
`1, 0.4, 0.4`, since each needs the partner `1`. -/
theorem remark_R5_not_all_matched :
    ¬ ∃ σ : Fin 2 → Fin 3, Function.Injective σ ∧
      ∀ k, (![1, 1 / 2] : Fin 2 → ℝ) k ≤ (![1, 0.4, 0.4] : Fin 3 → ℝ) (σ k) := by
  rintro ⟨σ, hσ, h⟩
  have key : ∀ i : Fin 3, (1 / 2 : ℝ) ≤ (![1, 0.4, 0.4] : Fin 3 → ℝ) i → i = 0 := by
    intro i hi
    fin_cases i
    · rfl
    · norm_num at hi
    · norm_num at hi
  have h0 : σ 0 = 0 := key _ (le_trans (by norm_num) (h 0))
  have h1 : σ 1 = 0 := key _ (le_trans (by norm_num) (h 1))
  exact absurd (hσ (h0.trans h1.symm)) (by decide)

/-- Remark R.5: a level `1/2` set aside against `Tr B = 1.8` costs a remainder above `0.24`,
since `log(1 + 0.5/1.8) > 0.24`. -/
theorem remark_R5_remainder (ε : ℝ) (h : (1 / 2 : ℝ) ≤ (Real.exp ε - 1) * 1.8) : 0.24 < ε := by
  have he : Real.exp 0.24 < 1 + 0.5 / 1.8 :=
    exp_lt_of_split 0.24 0 0.24 (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num) _
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have : Real.exp 0.24 < Real.exp ε := by linarith
  exact Real.exp_lt_exp.mp this

/-! ## The free-field cutoff -/

/-- The free-field cutoff `Λ₀ = 2 log(2 + √3)`, the top of the massless one-particle band. -/
noncomputable def Lambda0 : ℝ := 2 * Real.log (2 + √3)

/-- `Λ₀ > 2.6339`. -/
theorem lambda0_gt : (2.6339 : ℝ) < Lambda0 := by
  have hs : (1.73205 : ℝ) < √3 := by
    rw [show (1.73205 : ℝ) = √(1.73205 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have he : Real.exp 1.31695 < 2 + 1.73205 :=
    exp_lt_of_split 1.31695 1 0.31695 (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) _
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hl : (1.31695 : ℝ) < Real.log (2 + √3) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith
  unfold Lambda0
  linarith

/-- `Λ₀ < 2.634`. -/
theorem lambda0_lt : Lambda0 < 2.634 := by
  have hs : √3 < 1.732051 := by
    rw [show (1.732051 : ℝ) = √(1.732051 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have he : 2 + 1.732051 < Real.exp 1.317 :=
    exp_split_lower 1.317 1 0.317 (by norm_num) (by norm_num) 10 _
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hl : Real.log (2 + √3) < 1.317 := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    linarith
  unfold Lambda0
  linarith

/-- `Λ₀ = 2 arsinh √3`. -/
theorem lambda0_eq_two_arsinh : Lambda0 = 2 * Real.arsinh √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h4 : √(1 + √3 ^ 2) = 2 := by
    rw [h3, show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold Lambda0 Real.arsinh
  rw [h4, add_comm (√3) 2]

/-- `2 arsinh(1/√2) = log(2 + √3)`, so `Λ₀ = 4 arsinh(1/√2)`. -/
theorem two_arsinh_half_sqrt_two : 2 * Real.arsinh (√2 / 2) = Real.log (2 + √3) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √(3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have h23 : √2 * √(3 / 2) = √3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hin : (1 : ℝ) + (√2 / 2) ^ 2 = 3 / 2 := by
    rw [div_pow, h2]
    norm_num
  have hz : (√2 / 2 + √(3 / 2)) ^ 2 = 2 + √3 := by
    linear_combination (1 / 4 : ℝ) * h2 + h23 + h3
  have hlog := Real.log_pow (√2 / 2 + √(3 / 2)) 2
  push_cast at hlog
  unfold Real.arsinh
  rw [hin, ← hlog, hz]

/-- `Λ₀/2 = 2 arsinh(1/√2)`. -/
theorem lambda0_half : Lambda0 / 2 = 2 * Real.arsinh (√2 / 2) := by
  rw [two_arsinh_half_sqrt_two]
  unfold Lambda0
  ring

/-- `e^{Λ₀} = (2 + √3)² = 7 + 4√3`. -/
theorem exp_lambda0 : Real.exp Lambda0 = 7 + 4 * √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 2 + √3 := by positivity
  unfold Lambda0
  rw [two_mul, Real.exp_add, Real.exp_log hpos]
  linear_combination h3

/-! ## One refinement step of the free modes: Lemma R.7 -/

/-- The one-particle energy `ω = 2 arsinh(½ √(μ² + k̂²))`, as a function of `μ` and `k̂²`. -/
noncomputable def omega (μ khat2 : ℝ) : ℝ := 2 * Real.arsinh (√(μ ^ 2 + khat2) / 2)

/-- `k̂² = Σᵢ 4 sin²(kᵢ/2)` for a dual momentum of a three-dimensional cube. -/
noncomputable def khat2 (k : Fin 3 → ℝ) : ℝ := ∑ i, 4 * Real.sin (k i / 2) ^ 2

/-- `sin²(k/2) ≤ 4 sin²(k/4)`. -/
theorem sin_half_sq_le (k : ℝ) : Real.sin (k / 2) ^ 2 ≤ 4 * Real.sin (k / 4) ^ 2 := by
  have h : Real.sin (k / 2) = 2 * Real.sin (k / 4) * Real.cos (k / 4) := by
    rw [show k / 2 = 2 * (k / 4) by ring, Real.sin_two_mul]
  rw [h]
  nlinarith [Real.cos_sq_le_one (k / 4), sq_nonneg (Real.sin (k / 4)),
    mul_nonneg (sq_nonneg (Real.sin (k / 4))) (sub_nonneg.mpr (Real.cos_sq_le_one (k / 4)))]

/-- Lemma R.7(a), the momenta: the coarse `k̂²` is at most four times the fine `k̂²` of the
same physical momentum. -/
theorem khat2_refine (k : Fin 3 → ℝ) : khat2 k ≤ 4 * khat2 (fun i => k i / 2) := by
  unfold khat2
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have := sin_half_sq_le (k i)
  have e : k i / 2 / 2 = k i / 4 := by ring
  simp only [e]
  linarith

/-- `arsinh(2u) ≤ 2 arsinh u` for `u ≥ 0`. -/
theorem arsinh_two_mul_le (u : ℝ) (hu : 0 ≤ u) : Real.arsinh (2 * u) ≤ 2 * Real.arsinh u := by
  have h : 2 * u ≤ Real.sinh (2 * Real.arsinh u) := by
    rw [Real.sinh_two_mul, Real.sinh_arsinh]
    nlinarith [Real.one_le_cosh (Real.arsinh u)]
  have := Real.arsinh_le_arsinh.mpr h
  rwa [Real.arsinh_sinh] at this

/-- Lemma R.7(a): if `0 ≤ μ' ≤ 2μ` and `k̂'² ≤ 4 k̂²`, then `ω_{μ'}(k') ≤ 2 ω_μ(k)`. -/
theorem omega_refine (μ μ' K K' : ℝ) (hμ' : 0 ≤ μ') (hμμ : μ' ≤ 2 * μ) (hKK : K' ≤ 4 * K) : omega μ' K' ≤ 2 * omega μ K := by
  unfold omega
  have hu : 0 ≤ √(μ ^ 2 + K) / 2 := by positivity
  have h4 : √(4 * (μ ^ 2 + K)) = 2 * √(μ ^ 2 + K) := by
    rw [Real.sqrt_mul (by norm_num),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hv : √(μ' ^ 2 + K') / 2 ≤ 2 * (√(μ ^ 2 + K) / 2) := by
    have hm : μ' ^ 2 ≤ 4 * μ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hμμ) (by linarith : (0 : ℝ) ≤ 2 * μ + μ')]
    have : √(μ' ^ 2 + K') ≤ √(4 * (μ ^ 2 + K)) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have h1 := Real.arsinh_le_arsinh.mpr hv
  have h2 := arsinh_two_mul_le _ hu
  linarith

/-- An added momentum component, `π/2 ≤ |k| ≤ π`, has `4 sin²(k/2) ≥ 4 sin²(π/4) = 2`. -/
theorem added_component (k : ℝ) (h1 : Real.pi / 2 ≤ |k|) (h2 : |k| ≤ Real.pi) :
    2 ≤ 4 * Real.sin (k / 2) ^ 2 := by
  have hsq : Real.sin (k / 2) ^ 2 = Real.sin (|k| / 2) ^ 2 := by
    rcases abs_choice k with h | h
    · rw [h]
    · rw [h, neg_div, Real.sin_neg, neg_sq]
  have hs : √2 / 2 ≤ Real.sin (|k| / 2) := by
    rw [← Real.sin_pi_div_four]
    apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_pos]
  have h2' : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 / 2 := by positivity
  have := pow_le_pow_left₀ hs0 hs 2
  rw [hsq]
  nlinarith [this, h2']

/-- An added momentum of the fine cube has `k̂² ≥ 2`. -/
theorem khat2_added (k : Fin 3 → ℝ) (i : Fin 3) (h1 : Real.pi / 2 ≤ |k i|)
    (h2 : |k i| ≤ Real.pi) : 2 ≤ khat2 k := by
  unfold khat2
  calc (2 : ℝ) ≤ 4 * Real.sin (k i / 2) ^ 2 := added_component _ h1 h2
    _ ≤ ∑ j, 4 * Real.sin (k j / 2) ^ 2 :=
        Finset.single_le_sum (f := fun j => 4 * Real.sin (k j / 2) ^ 2)
          (fun j _ => by positivity) (Finset.mem_univ i)

/-- Lemma R.7(b): a mode with `k̂² ≥ 2` has `ω_μ ≥ Λ₀/2`, whatever `μ`. -/
theorem omega_added (μ K : ℝ) (hK : 2 ≤ K) : Lambda0 / 2 ≤ omega μ K := by
  rw [lambda0_half]
  unfold omega
  have : √2 ≤ √(μ ^ 2 + K) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg μ])
  have := Real.arsinh_le_arsinh.mpr (show √2 / 2 ≤ √(μ ^ 2 + K) / 2 by linarith)
  linarith

/-! ## The remainder of the free matching: Theorem R.8(i) -/

/-- `-log(1 - x) ≤ x/(1 - x) ≤ y/(1 - y)` for `x ≤ y < 1`. -/
theorem neg_log_one_sub_le (x y : ℝ) (hxy : x ≤ y) (hy : y < 1) :
    -Real.log (1 - x) ≤ y / (1 - y) := by
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos h1x
  have hinv : (1 - x)⁻¹ ≤ (1 - y)⁻¹ := inv_anti₀ h1y (by linarith)
  have ht : (1 - y)⁻¹ * (1 - y) = 1 := inv_mul_cancel₀ h1y.ne'
  rw [div_eq_mul_inv]
  nlinarith

/-- A finite family of modes each with `x_k ≤ y < 1` contributes at most `#s · y/(1 - y)`. -/
theorem added_modes_sum {κ : Type*} (s : Finset κ) (x : κ → ℝ) (y : ℝ)
    (hxy : ∀ k ∈ s, x k ≤ y) (hy : y < 1) :
    ∑ k ∈ s, -Real.log (1 - x k) ≤ s.card * (y / (1 - y)) := by
  calc ∑ k ∈ s, -Real.log (1 - x k) ≤ ∑ _k ∈ s, y / (1 - y) :=
        Finset.sum_le_sum (fun k hk => neg_log_one_sub_le _ _ (hxy k hk) hy)
    _ = s.card * (y / (1 - y)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The bound `56 T³ e^{-Λ₀T}/(1 - e^{-Λ₀T})` of Theorem R.8(i). -/
noncomputable def remainderBound (T : ℕ) : ℝ :=
  56 * (T : ℝ) ^ 3 * Real.exp (-(Lambda0 * T)) / (1 - Real.exp (-(Lambda0 * T)))

/-- Theorem R.8(i), the remainder: the `56 T³` added modes, each with `ω ≥ Λ₀/2`
(Lemma R.7(b)), give `D_T = -Σ log(1 - e^{-2Tω}) ≤ 56 T³ e^{-Λ₀T}/(1 - e^{-Λ₀T})`. -/
theorem remainder_le_bound {κ : Type*} (T : ℕ) (hT : 1 ≤ T) (s : Finset κ)
    (hs : (s.card : ℝ) = 56 * (T : ℝ) ^ 3) (w : κ → ℝ) (hw : ∀ k ∈ s, Lambda0 / 2 ≤ w k) :
    ∑ k ∈ s, -Real.log (1 - Real.exp (-(2 * T * w k))) ≤ remainderBound T := by
  have hL : 0 < Lambda0 := by linarith [lambda0_gt]
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hy : Real.exp (-(Lambda0 * T)) < 1 := by
    calc Real.exp (-(Lambda0 * T)) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero
  have hmode : ∀ k ∈ s, Real.exp (-(2 * T * w k)) ≤ Real.exp (-(Lambda0 * T)) := by
    intro k hk
    apply Real.exp_le_exp.mpr
    have := hw k hk
    nlinarith
  have := added_modes_sum s _ _ hmode hy
  rw [hs] at this
  unfold remainderBound
  rw [mul_div_assoc]
  exact this

/-! ## The matched mass: Theorem R.8(iv) -/

/-- The lowest level `ω_μ(0) = 2 arsinh(μ/2)`. -/
theorem omega_zero (μ : ℝ) (hμ : 0 ≤ μ) : omega μ 0 = 2 * Real.arsinh (μ / 2) := by
  unfold omega
  rw [add_zero, Real.sqrt_sq hμ]

/-- Theorem R.8(iv): `2E₁(A) ≥ E₁(B)` if and only if `μ' ≤ μ √(4 + μ²)`. -/
theorem lowest_level_sharp (μ μ' : ℝ) (hμ : 0 < μ) (hμ' : 0 < μ') :
    omega μ' 0 ≤ 2 * omega μ 0 ↔ μ' ≤ μ * √(4 + μ ^ 2) := by
  rw [omega_zero μ hμ.le, omega_zero μ' hμ'.le]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs : √(4 + μ ^ 2) = 2 * √(1 + (μ / 2) ^ 2) := by
    rw [show 4 + μ ^ 2 = 4 * (1 + (μ / 2) ^ 2) by ring, Real.sqrt_mul (by norm_num), h4]
  have hsinh : Real.sinh (2 * Real.arsinh (μ / 2)) = μ * √(1 + (μ / 2) ^ 2) := by
    rw [Real.sinh_two_mul, Real.sinh_arsinh, Real.cosh_arsinh]
    ring
  have key : Real.arsinh (μ' / 2) ≤ 2 * Real.arsinh (μ / 2) ↔
      μ' / 2 ≤ μ * √(1 + (μ / 2) ^ 2) := by
    rw [← hsinh]
    conv_lhs => rw [← Real.arsinh_sinh (2 * Real.arsinh (μ / 2))]
    exact Real.arsinh_le_arsinh
  rw [hs]
  constructor
  · intro h
    have := key.mp (by linarith)
    linarith
  · intro h
    have := key.mpr (by linarith)
    linarith

/-- Theorem R.8(iv): `2E₁(A) = 4 arsinh(μ/2) < Λ₀` if and only if `μ < √2`. -/
theorem below_cutoff_iff (μ : ℝ) (hμ : 0 ≤ μ) : 2 * omega μ 0 < Lambda0 ↔ μ < √2 := by
  rw [omega_zero μ hμ]
  have hL := lambda0_half
  constructor
  · intro h
    have : Real.arsinh (μ / 2) < Real.arsinh (√2 / 2) := by linarith
    have := Real.arsinh_lt_arsinh.mp this
    linarith
  · intro h
    have := Real.arsinh_lt_arsinh.mpr (show μ / 2 < √2 / 2 by linarith)
    linarith

/-! ## The boxes of the closure conjecture -/

/-- `13.928 ≤ e^{Λ₀} = 7 + 4√3`. -/
theorem q_le_exp_lambda0 : (1741 / 125 : ℝ) ≤ Real.exp Lambda0 := by
  rw [exp_lambda0]
  have hs : (1.732 : ℝ) ≤ √3 := by
    rw [show (1.732 : ℝ) = √(1.732 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

/-- `112 S_j³ 2ʲ 10¹¹⁴⁶ < 13.928^{S_j}` for `S_j = 1012·2ʲ`. -/
theorem growth (j : ℕ) :
    (112 : ℝ) * ((1012 * 2 ^ j : ℕ) : ℝ) ^ 3 * 2 ^ j * 10 ^ 1146 <
      (1741 / 125 : ℝ) ^ (1012 * 2 ^ j) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    set N : ℕ := 1012 * 2 ^ j with hN
    have e1 : 1012 * 2 ^ (j + 1) = 2 * N := by rw [hN]; ring
    rw [e1, pow_mul']
    have hN0 : 0 < N := by rw [hN]; positivity
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    have hA16 : (16 : ℝ) ≤ 112 * (N : ℝ) ^ 3 * 2 ^ j * 10 ^ 1146 := by
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
      have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have h10 : (1 : ℝ) ≤ 10 ^ 1146 := one_le_pow₀ (by norm_num)
      have hp : (1 : ℝ) ≤ (N : ℝ) ^ 3 * 2 ^ j * 10 ^ 1146 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h2j) h10
      nlinarith
    have hA0 : (0 : ℝ) ≤ 112 * (N : ℝ) ^ 3 * 2 ^ j * 10 ^ 1146 := by positivity
    have hA_eq : (112 : ℝ) * ((2 * N : ℕ) : ℝ) ^ 3 * 2 ^ (j + 1) * 10 ^ 1146 =
        16 * (112 * (N : ℝ) ^ 3 * 2 ^ j * 10 ^ 1146) := by
      push_cast
      ring
    rw [hA_eq]
    calc 16 * (112 * (N : ℝ) ^ 3 * 2 ^ j * 10 ^ 1146)
        ≤ (112 * (N : ℝ) ^ 3 * 2 ^ j * 10 ^ 1146) * (112 * (N : ℝ) ^ 3 * 2 ^ j * 10 ^ 1146) :=
          mul_le_mul_of_nonneg_right hA16 hA0
      _ < (1741 / 125 : ℝ) ^ N * (1741 / 125 : ℝ) ^ N := mul_lt_mul'' ih ih hA0 hA0
      _ = ((1741 / 125 : ℝ) ^ N) ^ 2 := by ring

/-- Theorem R.8, final claim: on the boxes `T = S_j = 1012·2ʲ` of Conjecture R.3 the
remainder bound is below `10⁻¹¹⁴⁶·2⁻ʲ`. -/
theorem remainder_lt (j : ℕ) : remainderBound (1012 * 2 ^ j) < (1 / 2) ^ j / 10 ^ 1146 := by
  have hg := growth j
  set N : ℕ := 1012 * 2 ^ j with hN
  have hN0 : 0 < N := by rw [hN]; positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  unfold remainderBound
  set y := Real.exp (-(Lambda0 * N)) with hy_def
  have hy0 : 0 < y := Real.exp_pos _
  have hQ0 : (0 : ℝ) < (1741 / 125 : ℝ) ^ N := by positivity
  have hyQ : y ≤ ((1741 / 125 : ℝ) ^ N)⁻¹ := by
    rw [hy_def, Real.exp_neg, mul_comm, Real.exp_nat_mul]
    exact inv_anti₀ hQ0 (pow_le_pow_left₀ (by norm_num) q_le_exp_lambda0 N)
  have hQ2 : (2 : ℝ) ≤ (1741 / 125 : ℝ) ^ N := by
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
    have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h10 : (1 : ℝ) ≤ 10 ^ 1146 := one_le_pow₀ (by norm_num)
    have hp : (1 : ℝ) ≤ (N : ℝ) ^ 3 * 2 ^ j * 10 ^ 1146 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h2j) h10
    nlinarith
  have hy2 : y ≤ 1 / 2 := by
    have : ((1741 / 125 : ℝ) ^ N)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hQ2
    linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have h1 : 56 * (N : ℝ) ^ 3 * y / (1 - y) ≤ 112 * (N : ℝ) ^ 3 * y := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ (N : ℝ) ^ 3 * y := by positivity
    nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ 1 / 2 - y)]
  have h2 : 112 * (N : ℝ) ^ 3 * y ≤ 112 * (N : ℝ) ^ 3 * ((1741 / 125 : ℝ) ^ N)⁻¹ :=
    mul_le_mul_of_nonneg_left hyQ (by positivity)
  have h3 : 112 * (N : ℝ) ^ 3 * ((1741 / 125 : ℝ) ^ N)⁻¹ < (1 / 2) ^ j / 10 ^ 1146 := by
    rw [← div_eq_mul_inv, one_div_pow, div_div, div_lt_div_iff₀ hQ0 (by positivity)]
    linarith
  linarith

/-- Corollary of Theorem R.8: on the boxes of Conjecture R.3 the free remainder is below the
budget `e_j = 10⁻⁷·2⁻ʲ`. -/
theorem free_fields_close (j : ℕ) : remainderBound (1012 * 2 ^ j) < ej j := by
  have h := remainder_lt j
  have : (1 / 2 : ℝ) ^ j / 10 ^ 1146 ≤ (1 / 2) ^ j / 10 ^ 7 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  unfold ej
  linarith

/-- `Σ_{j<n} D_{S_j} < 10⁻¹¹⁰⁰` (Corollary R.9). -/
theorem remainder_sum (n : ℕ) :
    ∑ j ∈ range n, remainderBound (1012 * 2 ^ j) < 1 / 10 ^ 1100 := by
  have h : ∑ j ∈ range n, remainderBound (1012 * 2 ^ j) ≤
      ∑ j ∈ range n, (1 / 2 : ℝ) ^ j / 10 ^ 1146 :=
    Finset.sum_le_sum (fun j _ => (remainder_lt j).le)
  rw [← Finset.sum_div] at h
  have h2 : (∑ j ∈ range n, (1 / 2 : ℝ) ^ j) / 10 ^ 1146 ≤ 2 / 10 ^ 1146 :=
    div_le_div_of_nonneg_right (sum_geometric_two_le n) (by norm_num)
  have h3 : (2 : ℝ) / 10 ^ 1146 < 1 / 10 ^ 1100 := by norm_num
  linarith

/-! ## The closure scheme for the free field: Corollary R.9 -/

/-- `2 arsinh(1/32) > 0.062489`. -/
theorem arsinh_inv32 : (0.062489 : ℝ) < 2 * Real.arsinh (1 / 32) := by
  have hs : (1.00048816 : ℝ) ≤ √(1 + (1 / 32) ^ 2) := by
    rw [show (1.00048816 : ℝ) = √(1.00048816 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have he : Real.exp 0.0312445 < 1 / 32 + 1.00048816 :=
    exp_lt_of_split 0.0312445 0 0.0312445 (by norm_num) (by norm_num) (by norm_num) 5
      (by norm_num) _ (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hl : (0.0312445 : ℝ) < Real.arsinh (1 / 32) := by
    unfold Real.arsinh
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    linarith
  linarith

/-- Every mode of the free field with lattice mass `μ ≥ 1/16` has `ω > 0.062489`. -/
theorem omega_ge_of_mass (μ K : ℝ) (hμ : 1 / 16 ≤ μ) (hK : 0 ≤ K) : 0.062489 < omega μ K := by
  unfold omega
  have h1 : μ ≤ √(μ ^ 2 + K) := by
    have := Real.sqrt_le_sqrt (show μ ^ 2 ≤ μ ^ 2 + K by linarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have h2 := Real.arsinh_le_arsinh.mpr (show (1 : ℝ) / 32 ≤ √(μ ^ 2 + K) / 2 by linarith)
  linarith [arsinh_inv32]

/-- Corollary R.9: `(2T∗)³ e^{-63.23}/(1 - e^{-63.23}) < 2.9·10⁻¹⁸`. -/
theorem pressure_tail :
    (2024 : ℝ) ^ 3 * (Real.exp (-63.23) / (1 - Real.exp (-63.23))) < 29 / 10 ^ 19 := by
  have hE : (287 * 10 ^ 25 : ℝ) < Real.exp 63.23 :=
    exp_split_lower 63.23 63 0.23 (by norm_num) (by norm_num) 8 _
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [Real.exp_neg]
  have hE0 : 0 < Real.exp 63.23 := Real.exp_pos _
  have hu : (Real.exp 63.23)⁻¹ ≤ (287 * 10 ^ 25 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hE.le
  have hu0 : 0 < (Real.exp 63.23)⁻¹ := inv_pos.mpr hE0
  have hc : (287 * 10 ^ 25 : ℝ)⁻¹ < 1 / 10 ^ 27 := by norm_num
  have h1 : 0 < 1 - (Real.exp 63.23)⁻¹ := by linarith
  rw [← mul_div_assoc, div_lt_iff₀ h1]
  have hc2 : (2024 : ℝ) ^ 3 * (287 * 10 ^ 25 : ℝ)⁻¹ + 29 / 10 ^ 19 * (287 * 10 ^ 25 : ℝ)⁻¹ <
      29 / 10 ^ 19 := by norm_num
  nlinarith

/-- The level step of Corollary R.9: `e^{-y} < 3.1·10⁻¹⁸` forces `y > 40`. -/
theorem level_gt_forty (y : ℝ) (h : Real.exp (-y) < 31 / 10 ^ 19) : 40 < y := by
  by_contra hy
  have hy' : y ≤ 40 := not_lt.mp hy
  have h1 : Real.exp (-40) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp 40 ≤ 2.7182818286 ^ 40 := by
    rw [show (40 : ℝ) = (40 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 40
  have h3 : Real.exp (-40) = (Real.exp 40)⁻¹ := Real.exp_neg 40
  have h4 : ((2.7182818286 : ℝ) ^ 40)⁻¹ ≤ (Real.exp 40)⁻¹ := inv_anti₀ (Real.exp_pos _) h2
  have h5 : (31 / 10 ^ 19 : ℝ) < ((2.7182818286 : ℝ) ^ 40)⁻¹ := by norm_num
  linarith

/-- `e^X - 1 < 3.1·10⁻¹⁸` for `0 ≤ X < 3·10⁻¹⁸`. -/
theorem exp_sub_one_small (X : ℝ) (h0 : 0 ≤ X) (h : X < 3 / 10 ^ 18) :
    Real.exp X - 1 < 31 / 10 ^ 19 := by
  have hb := Real.exp_bound' h0 (by linarith) (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  nlinarith [mul_nonneg h0 h0, mul_le_mul_of_nonneg_left h.le h0]

/-- Corollary R.9, the pressure: the telescoped matchings along `μ ↦ 2μ` and the tail bound
at the end of the orbit give `X^fr(T∗ 2ⁿ; μ) < 3·10⁻¹⁸`. -/
theorem free_closure_scheme (X : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, X k ≤ X (k + 1) + remainderBound (1012 * 2 ^ (n - 1 - k)))
    (htail : X n ≤ (2024 : ℝ) ^ 3 * (Real.exp (-63.23) / (1 - Real.exp (-63.23)))) :
    X 0 < 3 / 10 ^ 18 := by
  have ht := telescope X (fun j => remainderBound (1012 * 2 ^ j)) n h
  have hs := remainder_sum n
  have hp := pressure_tail
  have hc : (1 : ℝ) / 10 ^ 1100 + 29 / 10 ^ 19 < 3 / 10 ^ 18 := by norm_num
  linarith

/-- Corollary R.9, the level: `1 + e^{-T E₁} ≤ e^X` with `0 ≤ X < 3·10⁻¹⁸` gives `T E₁ > 40`. -/
theorem free_closure_level (T E₁ X : ℝ) (hX0 : 0 ≤ X) (hX : X < 3 / 10 ^ 18)
    (htr : 1 + Real.exp (-(T * E₁)) ≤ Real.exp X) : 40 < T * E₁ := by
  have := exp_sub_one_small X hX0 hX
  exact level_gt_forty _ (by linarith)

/-- Corollary R.9, the tail: `(2T∗)³` modes, each with `T∗ ω > 63.23`, contribute at most
`(2T∗)³ e^{-63.23}/(1 - e^{-63.23}) < 2.9·10⁻¹⁸`. -/
theorem free_tail_modes {κ : Type*} (s : Finset κ) (hs : (s.card : ℝ) = 2024 ^ 3)
    (w : κ → ℝ) (hw : ∀ k ∈ s, 0.062489 < w k) :
    ∑ k ∈ s, -Real.log (1 - Real.exp (-(1012 * w k))) < 29 / 10 ^ 19 := by
  have hy : Real.exp (-63.23) < 1 := by
    calc Real.exp (-63.23) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero
  have hmode : ∀ k ∈ s, Real.exp (-(1012 * w k)) ≤ Real.exp (-63.23) := by
    intro k hk
    apply Real.exp_le_exp.mpr
    have := hw k hk
    linarith
  have := added_modes_sum s _ _ hmode hy
  rw [hs] at this
  linarith [pressure_tail]

/-! ## No closure for `Z₂`: Theorem R.11 -/

/-- `log(8/1.007) > 2.072`. -/
theorem log_eight_div_gt : (2.072 : ℝ) < Real.log (8 / 1.007) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact exp_lt_of_split 2.072 2 0.072 (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num) _
    (by norm_num [Finset.sum_range_succ, Nat.factorial])

/-- The twisted free energy at `K = 2.495`: with `d = 4`, `Ẑ₀/Z = (1 + Σ_{z≠0} Z_z/Z)/8`, so
seven nonzero temporal twisted ratios at most `10⁻³` give
`F_tw = log(Z/Ẑ₀) ≥ log(8/1.007) > 2.072`. -/
theorem twisted_free_energy_lb (r : Fin 7 → ℝ) (hr0 : ∀ i, 0 ≤ r i)
    (hr : ∀ i, r i ≤ 1 / 1000) :
    2.072 < Real.log (8 / (1 + ∑ i, r i)) := by
  have hs : ∑ i, r i ≤ 7 / 1000 := by
    calc ∑ i, r i ≤ ∑ _i : Fin 7, (1 / 1000 : ℝ) := Finset.sum_le_sum (fun i _ => hr i)
      _ = 7 / 1000 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have hs0 : 0 ≤ ∑ i, r i := Finset.sum_nonneg (fun i _ => hr0 i)
  have hmono : Real.log (8 / 1.007) ≤ Real.log (8 / (1 + ∑ i, r i)) := by
    apply Real.log_le_log (by norm_num)
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith [log_eight_div_gt]

/-- Theorem R.11(a), the contradiction: refinement inequalities along the orbit of `9.98`
with budgets `ε_j` telescope to `X(T₀ 2ⁿ; 9.98) < 2.07`, which the twisted free energy
`X ≥ F_tw ≥ log(8/1.007)` excludes. -/
theorem z2_no_closure (X ε : ℕ → ℝ) (n : ℕ)
    (htel : ∀ k < n, X k ≤ X (k + 1) + ε (n - 1 - k))
    (hbase : X n + ∑ j ∈ range n, ε j < 2.07)
    (hlow : Real.log (8 / 1.007) ≤ X 0) : False := by
  have ht := telescope X ε n htel
  have hl := log_eight_div_gt
  linarith

end YangMills.ClosureConjecture
