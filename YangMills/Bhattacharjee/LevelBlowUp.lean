import YangMills.ClosureConjecture

/-!
# The level blow-up and the total pressure

Finite algebra of Subsections R.6 and R.7 (partial results on the closure conjecture, the
category of matchings, the exact matching remainder) and of the subsections "Blow-up at infinite
coupling and a bound for `Θ`" and "The Ford–Roman tradeoff and the total pressure" of the paper.
Eigenvalue lists are finite. The closure conjecture itself is not proved here or in the paper
beyond `β_W = 0.4373` on the base box: these statements isolate the quantity that it bounds.

* `Morphism`, `Morphism.refl`, `Morphism.comp` : the category of matchings; the remainders are
  subadditive (Lemma "remainders are subadditive").
* `matched_iff_morphism` : level matching is the case of the exponents `2m` and `m`.
* `unmatched_count` : every matching leaves out at least `N_A(t) - N_B(t)` levels above `s ≤ t`,
  the lower bound in Theorem T(a).
* `remainder_lower`, `remainder_upper` : Theorem T(b).
* `blowup_trace` : the levels sent into an added block weigh at most its trace
  (Proposition "factorisation through the blow-up").
* `sum_inv_sq_le`, `budget'_sum`, `closure_chain_pressure'` : a larger remainder still gives
  `X ≤ 3.40·10⁻⁵ < 1/28684`.
* `small_term_of_sum`, `no_neck_of_sum`, `scale_of_no_necks` : the bounds for the first box that
  passes the test, from the total pressure and from the absence of necks.
* `tail_quotient`, `ford_roman_pressure` : the tail of the total pressure, and the Ford–Roman
  power `t⁻⁴`, which costs `8K/3` on every box.
* `one_ladder_eps`, `one_ladder_scale`, `one_ladder_base`, `one_ladder_chain`,
  `one_ladder_window` : the constants of Bhattacharjee's `K`-deformed ladder, the same for every
  compact simple group.
* `one_ladder_deformed`, `deformation_product`, `absorber_factor`, `ladder_global_bound`,
  `constant_deformation_unbounded` : the `K`-deformation, whose logarithms add up along an orbit,
  and the global bound on the test scale that it gives.
* `arc_length`, `forced_quotient`, `forced_constants` : the numbers in the proof that a zero-free
  channel forces large zero-free regions.
-/

namespace YangMills.LevelBlowUp

open Finset YangMills.ClosureConjecture

/-! ## The category of matchings -/

/-- A morphism of remainder at most `r` between finite weighted lists `x` (the numbers `a_k^M`)
and `y` (the numbers `b_i^{M'}`): a partial injection `σ`, defined on `S`, with `x_k ≤ y_{σ(k)}`
on `S`, such that the entries left out weigh at most `(e^r - 1) Σ y`. -/
def Morphism {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (x : ι → ℝ) (y : κ → ℝ) (r : ℝ) : Prop :=
  ∃ (S : Finset ι) (σ : ι → κ), Set.InjOn σ S ∧ (∀ k ∈ S, x k ≤ y (σ k)) ∧
    ∑ k ∈ Sᶜ, x k ≤ (Real.exp r - 1) * ∑ i, y i

/-- The identity has remainder `0`. -/
theorem Morphism.refl {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) : Morphism x x 0 :=
  ⟨Finset.univ, id, Set.injOn_id _, fun _ _ => le_rfl, by simp⟩

/-- A morphism of remainder `r` gives `Σ x ≤ e^r Σ y`. -/
theorem Morphism.sum_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {x : ι → ℝ} {y : κ → ℝ} (hy : ∀ i, 0 ≤ y i) {r : ℝ} (h : Morphism x y r) :
    ∑ k, x k ≤ Real.exp r * ∑ i, y i := by
  classical
  obtain ⟨S, σ, hσ, h1, h2⟩ := h
  have h3 : ∑ k ∈ S, x k ≤ ∑ i, y i := by
    calc ∑ k ∈ S, x k ≤ ∑ k ∈ S, y (σ k) := Finset.sum_le_sum h1
      _ = ∑ i ∈ S.image σ, y i := (Finset.sum_image (f := y) hσ).symm
      _ ≤ ∑ i, y i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hy i)
  have h4 := Finset.sum_add_sum_compl S x
  linarith

/-- Remainders are subadditive: the composite of morphisms of remainders `u` and `v` is a
morphism of remainder `u + v`. -/
theorem Morphism.comp {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]
    [DecidableEq κ] {x : ι → ℝ} {y : κ → ℝ} {z : μ → ℝ} (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    {u v : ℝ} (hu : 0 ≤ u) (h1 : Morphism x y u) (h2 : Morphism y z v) :
    Morphism x z (u + v) := by
  have hyz := h2.sum_le hz
  obtain ⟨S, σ, hσ, hS, hSr⟩ := h1
  obtain ⟨T, τ, hτ, hT, hTr⟩ := h2
  refine ⟨S.filter (fun k => σ k ∈ T), τ ∘ σ, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact hσ ha.1 hb.1 (hτ ha.2 hb.2 hab)
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact (hS k hk.1).trans (hT _ hk.2)
  · -- the levels left out: those outside `S`, and those that `σ` sends outside `T`
    have hsplit : ∑ k ∈ (S.filter (fun k => σ k ∈ T))ᶜ, x k
        = ∑ k ∈ Sᶜ, x k + ∑ k ∈ S.filter (fun k => σ k ∉ T), x k := by
      have e1 := Finset.sum_add_sum_compl S x
      have e2 := Finset.sum_add_sum_compl (S.filter (fun k => σ k ∈ T)) x
      have e3 := Finset.sum_filter_add_sum_filter_not S (fun k => σ k ∈ T) x
      linarith
    have h3 : ∑ k ∈ S.filter (fun k => σ k ∉ T), x k ≤ ∑ i ∈ Tᶜ, y i := by
      calc ∑ k ∈ S.filter (fun k => σ k ∉ T), x k
          ≤ ∑ k ∈ S.filter (fun k => σ k ∉ T), y (σ k) :=
            Finset.sum_le_sum (fun k hk => hS k (Finset.mem_filter.mp hk).1)
        _ = ∑ i ∈ (S.filter (fun k => σ k ∉ T)).image σ, y i :=
            (Finset.sum_image (f := y)
              (hσ.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))).symm
        _ ≤ ∑ i ∈ Tᶜ, y i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
              exact Finset.mem_compl.mpr (Finset.mem_filter.mp hk).2
            · exact fun i _ _ => hy i
    have hu' : 0 ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
    have h4 := mul_le_mul_of_nonneg_left hyz hu'
    rw [hsplit, Real.exp_add]
    nlinarith

/-- Level matching (Definition R.1) is a morphism between the lists `a_k^{2m}` and `b_i^m`,
for `m ≥ 1` and nonnegative eigenvalues. -/
theorem matched_iff_morphism {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (a : ι → ℝ) (b : κ → ℝ) (hb : ∀ i, 0 ≤ b i) {m : ℕ} (hm : m ≠ 0) (ε : ℝ) :
    Matched a b m ε ↔ Morphism (fun k => a k ^ (2 * m)) (fun i => b i ^ m) ε := by
  have key : ∀ k i, a k ^ 2 ≤ b i ↔ a k ^ (2 * m) ≤ b i ^ m := fun k i => by
    rw [pow_mul]
    exact (pow_le_pow_iff_left₀ (sq_nonneg _) (hb i) hm).symm
  constructor
  · rintro ⟨S, σ, hσ, h1, h2⟩
    exact ⟨S, σ, hσ, fun k hk => (key k _).mp (h1 k hk), h2⟩
  · rintro ⟨S, σ, hσ, h1, h2⟩
    exact ⟨S, σ, hσ, fun k hk => (key k _).mpr (h1 k hk), h2⟩

/-! ## Theorem T: the exact matching remainder -/

/-- Theorem T(a), the lower bound: for `s ≤ t`, every matching leaves out at least
`N_A(t) - N_B(t)` levels with `a_k² ≥ s`, where `N_A(t)`, `N_B(t)` count the levels with
`a_k² ≥ t` and `b_i ≥ t`. -/
theorem unmatched_count {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {a : ι → ℝ} {b : κ → ℝ} (S : Finset ι) (σ : ι → κ) (hσ : Set.InjOn σ S)
    (h : ∀ k ∈ S, a k ^ 2 ≤ b (σ k)) {s t : ℝ} (hst : s ≤ t) :
    (Finset.univ.filter (fun k => t ≤ a k ^ 2)).card ≤
      (Finset.univ.filter (fun i => t ≤ b i)).card +
        (Sᶜ.filter (fun k => s ≤ a k ^ 2)).card := by
  have h1 := matched_counts S σ hσ h t
  have h2 : (Finset.univ.filter (fun k => t ≤ a k ^ 2)) ⊆
      S.filter (fun k => t ≤ a k ^ 2) ∪ Sᶜ.filter (fun k => s ≤ a k ^ 2) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_compl]
    by_cases hkS : k ∈ S
    · exact Or.inl ⟨hkS, hk.2⟩
    · exact Or.inr ⟨hkS, hst.trans hk.2⟩
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  omega

/-- Theorem T(b), the lower bound: a matching with remainder `ε ≥ 0` has
`max(0, X₁ - X₂) ≤ ε`, for the pressures `X₁`, `X₂` of the two cubes. -/
theorem remainder_lower {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {a : ι → ℝ} {b : κ → ℝ} (hb : ∀ i, 0 ≤ b i) {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : Matched a b m ε) (X₁ X₂ : ℝ) (h1 : ∑ k, a k ^ (2 * m) = Real.exp X₁)
    (h2 : ∑ i, b i ^ m = Real.exp X₂) : max 0 (X₁ - X₂) ≤ ε :=
  max_le hε (by linarith [refinement_of_matched hb h X₁ X₂ h1 h2])

/-- Theorem T(b), the upper bound: matching the two vacua alone has remainder at most the
pressure `X ≥ 0` of the fine cube. -/
theorem remainder_upper {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (a : ι → ℝ) (b : κ → ℝ) (hb : ∀ i, 0 ≤ b i) (k₀ : ι) (i₀ : κ) (ha₀ : a k₀ = 1)
    (hb₀ : b i₀ = 1) (m : ℕ) (X : ℝ) (hX : 0 ≤ X)
    (htr : ∑ k, a k ^ (2 * m) = Real.exp X) : Matched a b m X :=
  closure_of_small_pressure a b hb k₀ i₀ ha₀ hb₀ m X X hX htr le_rfl

/-- The level blow-up: if every entry of `x` is sent injectively to an entry at least as large of
`y` or of an added block `e`, then the entries sent into the block weigh at most `Σ e`. -/
theorem blowup_trace {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    {x : ι → ℝ} {y : κ → ℝ} {e : μ → ℝ} (he : ∀ i, 0 ≤ e i) (σ : ι → κ ⊕ μ)
    (hσ : Function.Injective σ) (h : ∀ k, x k ≤ Sum.elim y e (σ k)) :
    ∑ k ∈ Finset.univ.filter (fun k => (σ k).isRight), x k ≤ ∑ i, e i := by
  classical
  have h1 : ∑ k ∈ Finset.univ.filter (fun k => (σ k).isRight), x k ≤
      ∑ k ∈ Finset.univ.filter (fun k => (σ k).isRight), Sum.elim (fun _ => 0) e (σ k) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    have hx := h k
    cases hs : σ k with
    | inl i => simp [hs] at hk'
    | inr i => simpa [hs] using hx
  have h2 : ∑ k ∈ Finset.univ.filter (fun k => (σ k).isRight), Sum.elim (fun _ => 0) e (σ k) ≤
      ∑ i, Sum.elim (fun _ : κ => (0 : ℝ)) e i := by
    rw [← Finset.sum_image (f := Sum.elim (fun _ : κ => (0 : ℝ)) e) (hσ.injOn)]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    rintro (i | i) _ _
    · simp
    · simpa using he i
  have h3 : ∑ i, Sum.elim (fun _ : κ => (0 : ℝ)) e i = ∑ i, e i := by
    rw [Fintype.sum_sum_type]
    simp
  linarith

/-! ## A larger remainder still gives the gap -/

/-- `Σ_{j≤n} 1/(j+1)² ≤ 2 - 1/(n+1)`, an elementary form of `π²/6 < 2`. -/
theorem sum_inv_sq_le (n : ℕ) :
    ∑ j ∈ range (n + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
    have key : 1 / ((n : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ hn.ne' hn2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

/-- The larger budgets `e'_j = 10⁻⁷ (2⁻ʲ + (j+1)⁻²)`. -/
noncomputable def ej' (j : ℕ) : ℝ := ((1 / 2) ^ j + 1 / ((j : ℝ) + 1) ^ 2) / 10 ^ 7

/-- `Σ_{j<n} e'_j ≤ 4·10⁻⁷`. -/
theorem budget'_sum (n : ℕ) : ∑ j ∈ range n, ej' j ≤ 4 / 10 ^ 7 := by
  unfold ej'
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have h1 : ∑ j ∈ range n, (1 / 2 : ℝ) ^ j ≤ 2 := sum_geometric_two_le n
  have h2 : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
    cases n with
    | zero => norm_num
    | succ n =>
      have h := sum_inv_sq_le n
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  exact div_le_div_of_nonneg_right (by linarith) (by norm_num)

/-- A larger remainder still gives the gap: the telescoped inequalities with the budgets `e'_j`
and `X(T∗; βₙ) ≤ 3.36·10⁻⁵` give `X(T∗ 2ⁿ; β) ≤ 3.40·10⁻⁵ < 1/28684`. -/
theorem closure_chain_pressure' (X : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, X k ≤ X (k + 1) + ej' (n - 1 - k)) (hbase : X n ≤ 336 / 10 ^ 7) :
    X 0 ≤ 340 / 10 ^ 7 ∧ (340 / 10 ^ 7 : ℝ) < 1 / 28684 := by
  have ht := telescope X ej' n h
  have hs := budget'_sum n
  refine ⟨by linarith, by norm_num⟩

/-! ## One ladder for every compact simple group -/

/-- At `a = 1/18`, that is `g₀² h^∨ = 72` and `y = 48`, the star constant is `ε = 2/15`, so
`28/ε = 210` and `8/ε = 60`, for every group. -/
theorem one_ladder_eps : ((48 : ℝ) ^ 2 - 40 * 48 - 192) / (48 ^ 2 - 16 * 48 - 96) = 2 / 15 ∧
    (28 : ℝ) / (2 / 15) = 210 ∧ (8 : ℝ) / (2 / 15) = 60 := by
  norm_num

/-- The constant of the test scale at `a = 1/18`: `60 K(1/18) < 3078`, with
`K = log(18878976 a/ε) + 7 log(56/ε) - 7 + ε`. -/
theorem one_ladder_scale :
    60 * (Real.log 7866240 + 7 * Real.log 420 - 7 + 2 / 15) < 3078 := by
  have h1 : Real.log 7866240 + 7 * Real.log 420 = Real.log (7866240 * 420 ^ 7) := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h2 : Real.log (7866240 * 420 ^ 7) < 58.166 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact exp_split_lower 58.166 58 0.166 (by norm_num) (by norm_num) 5 _
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [h1]
  linarith

/-- The base of the ladder: `(32/63)¹⁶/64 < 3.1·10⁻⁷` and `(32/63)³²/64 < 10⁻¹¹ < 10⁻⁷`. -/
theorem one_ladder_base : (32 / 63 : ℝ) ^ 16 / 64 < 31 / 10 ^ 8 ∧
    (32 / 63 : ℝ) ^ 32 / 64 < 1 / 10 ^ 11 := by
  constructor <;> norm_num

/-- The chain for every group: the telescoped inequalities and the base bound give a pressure below
`6·10⁻⁷ < 1/8192`. -/
theorem one_ladder_chain (X : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, X k ≤ X (k + 1) + ej (n - 1 - k)) (hbase : X n < 31 / 10 ^ 8) :
    X 0 < 6 / 10 ^ 7 ∧ (6 / 10 ^ 7 : ℝ) < 1 / 8192 := by
  have ht := telescope X ej n h
  have hs := budget_sum n
  exact ⟨by linarith, by norm_num⟩

/-- The `K`-deformation: if the numbers `K_k` along an orbit have `Σ log K_k ≤ 2.39·10⁻³`, the
pressure at the top of the orbit is below the absorbing level `2.4·10⁻³`. -/
theorem one_ladder_deformed (X K : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, X k ≤ X (k + 1) + Real.log (K k))
    (hK : ∑ k ∈ range n, Real.log (K k) ≤ 239 / 10 ^ 5) (hbase : X n < 31 / 10 ^ 8) :
    X 0 < 24 / 10 ^ 4 := by
  have ht : ∀ m ≤ n, X 0 ≤ X m + ∑ k ∈ range m, Real.log (K k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      linarith [ih (by omega), h m (by omega)]
  have h1 := ht n le_rfl
  have h2 : (31 / 10 ^ 8 + 239 / 10 ^ 5 : ℝ) < 24 / 10 ^ 4 := by norm_num
  linarith

/-- The same condition written as a product of the numbers `K_k ≥ 1`. -/
theorem deformation_product (K : ℕ → ℝ) (n : ℕ) (hK : ∀ k, 1 ≤ K k)
    (h : ∏ k ∈ range n, K k ≤ Real.exp (239 / 10 ^ 5)) :
    ∑ k ∈ range n, Real.log (K k) ≤ 239 / 10 ^ 5 := by
  have h0 : ∀ k ∈ range n, K k ≠ 0 := fun k _ => by linarith [hK k]
  rw [← Real.log_prod h0]
  have hp : 0 < ∏ k ∈ range n, K k := prod_pos fun k _ => by linarith [hK k]
  calc Real.log (∏ k ∈ range n, K k) ≤ Real.log (Real.exp (239 / 10 ^ 5)) := Real.log_le_log hp h
    _ = 239 / 10 ^ 5 := Real.log_exp _

/-- The ladder gives a global bound on the test scale: `T* ≤ 9365 T e^Λ`. -/
theorem ladder_global_bound (Ts T L L0 : ℝ) (n : ℕ) (hT : 0 ≤ T) (hL0 : 0 ≤ L0)
    (hn : (2 : ℝ) ^ n ≤ 2 * Real.exp (L - L0))
    (h : Ts ≤ 148072 / 1012 * (32 * T * 2 ^ n)) : Ts ≤ 9365 * T * Real.exp L := by
  have h1 : Real.exp (L - L0) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
  have h2 : (2 : ℝ) ^ n ≤ 2 * Real.exp L := by linarith
  have h3 : T * 2 ^ n ≤ T * (2 * Real.exp L) := mul_le_mul_of_nonneg_left h2 hT
  have h4 : 0 ≤ T * Real.exp L := mul_nonneg hT (Real.exp_pos L).le
  nlinarith

/-- The factor `148072/1012` of the absorber. -/
theorem absorber_factor : (148072 / 1012 : ℝ) < 146.32 := by norm_num

/-- One constant `K > 1` repeated at every step passes every bound. -/
theorem constant_deformation_unbounded (K C : ℝ) (hK : 1 < K) : ∃ n : ℕ, C < n * Real.log K := by
  obtain ⟨n, hn⟩ := exists_nat_gt (C / Real.log K)
  exact ⟨n, (div_lt_iff₀ (Real.log_pos hK)).mp hn⟩

/-- The closure condition on a strong chart: the pressure of the box after `j` doublings,
`(32/63)^(32·2ʲ)/64`, is below the remainder `e_j = 10⁻⁷ 2⁻ʲ`. -/
theorem one_ladder_window (j : ℕ) : (32 / 63 : ℝ) ^ (32 * 2 ^ j) / 64 < ej j := by
  have h1 : j < 2 ^ j := Nat.lt_two_pow_self
  have h2 : (32 / 63 : ℝ) ^ (32 * 2 ^ j) ≤ (32 / 63) ^ (32 + 2 * j) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : (32 / 63 : ℝ) ^ (32 + 2 * j) ≤ (32 / 63) ^ 32 * (1 / 2) ^ j := by
    rw [pow_add, pow_mul (32 / 63 : ℝ) 2 j]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) j)
      (by positivity)
  have h4 : (0 : ℝ) < (1 / 2) ^ j := by positivity
  have h5 : (32 / 63 : ℝ) ^ 32 / 64 < 1 / 10 ^ 7 := by norm_num
  unfold ej
  nlinarith

/-! ## Necks and the total pressure

`x j` stands for the pressure `X(2ʲ T₀; β)` of the box after `j` doublings at a fixed coupling. -/

/-- If the pressures of the first `J + 1` boxes add up to at most `S < (J+1)/8192`, one of these
boxes passes the test `x ≤ 1/8192`. -/
theorem small_term_of_sum (x : ℕ → ℝ) (S : ℝ) (J : ℕ)
    (hS : ∑ j ∈ range (J + 1), x j ≤ S) (hJ : 8192 * S < J + 1) :
    ∃ j ≤ J, x j ≤ 1 / 8192 := by
  by_contra hex
  have hcon : ∀ j ≤ J, 1 / 8192 < x j := fun j hj => lt_of_not_ge fun hle => hex ⟨j, hj, hle⟩
  have h1 : ∑ _j ∈ range (J + 1), (1 / 8192 : ℝ) ≤ ∑ j ∈ range (J + 1), x j :=
    Finset.sum_le_sum (fun j hj => (hcon j (by have := Finset.mem_range.mp hj; omega)).le)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

/-- If all the pressures are nonnegative and their partial sums are at most `S`, there is no
`(m, 1/2)`-neck for `m ≥ 16384 S`. -/
theorem no_neck_of_sum (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) (S : ℝ) (m : ℕ)
    (hS : ∀ n, ∑ j ∈ range n, x j ≤ S) (hm : 16384 * S ≤ m) (j : ℕ) (hj : 1 / 8192 < x j) :
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ x (j + i) ≤ 1 / 2 * x j := by
  by_contra hex
  have hcon : ∀ i, 1 ≤ i → i ≤ m → 1 / 2 * x j < x (j + i) := fun i h1 h2 =>
    lt_of_not_ge fun hle => hex ⟨i, h1, h2, hle⟩
  have h1 : ∑ i ∈ range m, (1 / 16384 : ℝ) ≤ ∑ i ∈ range m, x (j + (i + 1)) := by
    apply Finset.sum_le_sum
    intro i hi
    have := hcon (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega)
    linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have h2 := hS (j + (m + 1))
  rw [Finset.sum_range_add] at h2
  have h3 : ∑ i ∈ range (m + 1), x (j + i) = ∑ i ∈ range m, x (j + (i + 1)) + x j := by
    rw [Finset.sum_range_succ']
    simp
  have h4 : 0 ≤ ∑ i ∈ range j, x i := Finset.sum_nonneg (fun i _ => hx i)
  linarith

/-- The bound for `Θ`: if the first box has pressure at most `B`, if above the test value the
pressure falls by the factor `θ` within `m` doublings, and if `θⁿ B ≤ 1/8192`, then a box passes
the test after at most `m n` doublings. -/
theorem scale_of_no_necks (x : ℕ → ℝ) (B θ : ℝ) (m n : ℕ) (hB : 0 ≤ B) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (h0 : x 0 ≤ B)
    (hneck : ∀ j, 1 / 8192 < x j → x j ≤ B → ∃ i, 1 ≤ i ∧ i ≤ m ∧ x (j + i) ≤ θ * x j)
    (hn : θ ^ n * B ≤ 1 / 8192) : ∃ j ≤ m * n, x j ≤ 1 / 8192 := by
  have key : ∀ k, (∃ j ≤ m * k, x j ≤ 1 / 8192) ∨ ∃ j ≤ m * k, x j ≤ θ ^ k * B := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨0, by omega, by simpa using h0⟩
    | succ k ih =>
      rcases ih with ⟨j, hj, hx⟩ | ⟨j, hj, hx⟩
      · exact Or.inl ⟨j, hj.trans (Nat.mul_le_mul_left m (Nat.le_succ k)), hx⟩
      · by_cases hs : x j ≤ 1 / 8192
        · exact Or.inl ⟨j, hj.trans (Nat.mul_le_mul_left m (Nat.le_succ k)), hs⟩
        · have hle : x j ≤ B := hx.trans (mul_le_of_le_one_left hB (pow_le_one₀ hθ0 hθ1))
          obtain ⟨i, _, him, hi⟩ := hneck j (not_le.mp hs) hle
          refine Or.inr ⟨j + i, by rw [Nat.mul_succ]; omega, hi.trans ?_⟩
          rw [pow_succ, mul_comm (θ ^ k) θ, mul_assoc]
          exact mul_le_mul_of_nonneg_left hx hθ0
  rcases key n with h | ⟨j, hj, hx⟩
  · exact h
  · exact ⟨j, hj, hx.trans hn⟩

/-- The tail of the total pressure below the test value: with `q = 8192/127² < 1`, the geometric
bound `1/(8192 (1 - q))` is below `1/4000`. -/
theorem tail_quotient : (8192 : ℝ) / 127 ^ 2 < 1 ∧
    1 / (8192 * (1 - (8192 : ℝ) / 127 ^ 2)) < 1 / 4000 := by
  constructor <;> norm_num

/-! ## The Ford–Roman power and the zero-free regions -/

/-- The Ford–Roman cap `K |s| t⁻⁴` on the thermal energy of the cube `|s| = 8 T³`, summed over
all times `t ≥ T`, is `8K/3`, whatever the size `T` of the box. -/
theorem ford_roman_pressure (K T : ℝ) (hT : 0 < T) :
    ∫ t in Set.Ioi T, K * (8 * T ^ 3) * t ^ (-4 : ℝ) = 8 / 3 * K := by
  rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT]
  have h : T ^ ((-4 : ℝ) + 1) = (T ^ 3)⁻¹ := by
    rw [show ((-4 : ℝ) + 1) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hT.le, Real.rpow_natCast]
  rw [h]
  have hT3 : T ^ 3 ≠ 0 := by positivity
  field_simp
  norm_num

/-- The hyperbolic length of the arc of the unit circle between the angles `π/3` and `2π/3`:
`log tan(π/3) - log tan(π/6) = log 3`. -/
theorem arc_length : Real.log (Real.tan (Real.pi / 3)) - Real.log (Real.tan (Real.pi / 6)) =
    Real.log 3 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [Real.tan_pi_div_three, Real.tan_pi_div_six, one_div, Real.log_inv, sub_neg_eq_add,
    ← Real.log_mul h3.ne' h3.ne', Real.mul_self_sqrt (by norm_num)]

/-- What the zero-free condition forces, the last step: with `q₁ ≥ log T / T`, `q₀ < q₁ + m₀/4`
and `T m₀ < 8 log T`, the quotient `q₀/q₁` is below `3`, so no pair of conjugate zeros, which
costs at least `log 3`, fits over the segment. -/
theorem forced_quotient (T L m₀ q₀ q₁ : ℝ) (hT : 0 < T) (h1 : L / T ≤ q₁)
    (h0 : q₀ < q₁ + m₀ / 4) (hm : T * m₀ < 8 * L) : q₀ < 3 * q₁ := by
  have h2 : L ≤ q₁ * T := (div_le_iff₀ hT).mp h1
  have h3 : T * (m₀ / 4) < T * (2 * q₁) := by nlinarith
  have h4 : m₀ / 4 < 2 * q₁ := lt_of_mul_lt_mul_left h3 hT.le
  linarith

/-- The constants of the same theorem: `384 · 4097 = 1573248` and `4097 log 2 > 1`. -/
theorem forced_constants : 384 * 4097 = 1573248 ∧ (1 : ℝ) < 4097 * Real.log 2 := by
  refine ⟨by norm_num, ?_⟩
  have := Real.log_two_gt_d9
  linarith

end YangMills.LevelBlowUp
