import Mathlib

/-!
# Bhattacharjee's tilted-marginal leakage bound: the exact parameters of the transfer

The two-step transfer theorem of the half decimation needs, besides the star condition
`(GSC_r)`, a leakage estimate. The earlier leakage lemma needs `13γ < 4` for the single-star
constant `γ = c s(c)`, `c = β_W/4`, which fails at `β_W = 0.4787`; Bhattacharjee's tilted-marginal
leakage bound needs only `2γ < 1`, which holds up to `β_W = 0.5615`. This module formalises the
exact arithmetic of the parameters: the constant `γ` itself, its closed form, the thresholds, and
the rows of the certified tables (radius condition, block Poincaré constant and gap). The
analytic estimates (the leakage bound, the contraction and the transfer theorem) are proved in the
paper.

* `IsSol`, `sum_eq_sval` : for every gauge `a`, every direction `b` adjacent to `a` and every
  solution `y` of `(I - c A₇^{(a)}) y = e_b`, with `A₇^{(a)}` the adjacency matrix of the
  cocktail-party graph `K_{2,2,2,2}` on the seven directions `≠ a`, the sum `1ᵀ y` equals
  `s(c) = (1 + c)/(1 - 4c - 6c²)`. So `s(c) = 1ᵀ (I - c A₇^{(a)})⁻¹ e_b` is the same for all
  adjacent `(a, b)` and `γ = c s(c) = c(1 + c)/(1 - 4c - 6c²)` (`gammaBar`, `gamma_eq`).
* `gammaBar_mono`, `two_gamma_lt_one`, `two_gamma_fails` : `2γ < 1` for `0 ≤ β_W ≤ 5615/10⁴`
  and `2γ > 1` at `5616/10⁴` (Corollary `cor:param`).
* `old_leakage_fails`, `old_leakage_947` : `13γ/4 > 1` at `β_W = 0.4787`, `13γ/4 < 0.972506` at
  `947/2000`.
* `Mr`, `Sr`, `Mr_eq`, `Sr_eq`, `Hcond`, `leakNew`, `leakOld` : the radius condition
  `2(1 + λa)L/λ + a/2 ≤ (r + 4)/4 - ε₀/(2 S_r)` with `a = 4γ/(1 - 2γ)`, `λ = ε₀/(2a(M_r + 1))`,
  `M_r = 16 C(r+4, 4)`, `S_r = 16 C(r+3, 3)`, and the leakage constants
  `L'_r(t) = 196 γ β_W t^{-r}/(1 - 2γt)` (Bhattacharjee's bound) and
  `L_r = (4/5) γ (5/8)^r/(1 - 13γ/4)` (the earlier bound).
* `g2_row_4735`, `g2_row_4787`, `g2_row_half`, `g2_row_055` : rows of the table of the transfer theorem with
  `2γ < 1` (`2γt < 1`, the radius condition at `r` and its failure at `r - 1`, `BP(n, ϖ)` and the
  gap), including `β_W = 0.4787`, where `13γ < 4` fails.
* `tg_row_47`, `tg_row_59_125`, `tg_row_473`, `tg_row_947` : the four rows of the block
  Poincaré inequality up to `β_W = 0.4735` (Corollary `tg:cor:gap`), with the earlier leakage
  constant.
-/

namespace YangMills.Bhattacharjee.Transfer

/-! ## The single-star constant `γ` -/

/-- The directions `σ ∈ {±1, …, ±4}`, as (axis, sign); two directions are adjacent in
`K_{2,2,2,2}` when their axes differ. -/
abbrev Dir := Fin 4 × Bool

/-- The seven directions other than the gauge direction `a`. -/
def others (a : Dir) : Finset Dir := Finset.univ.filter (· ≠ a)

/-- `y` solves `(I - c A₇^{(a)}) y = e_b` on the seven directions other than `a`. -/
def IsSol (c : ℚ) (a b : Dir) (y : Dir → ℚ) : Prop :=
  ∀ t ∈ others a, y t - c * ∑ u ∈ (others a).filter (fun u => u.1 ≠ t.1), y u =
    if t = b then 1 else 0

/-- `s(c) = (1 + c)/(1 - 4c - 6c²)`. -/
def sval (c : ℚ) : ℚ := (1 + c) / (1 - 4 * c - 6 * c ^ 2)

theorem axis_card_self : ∀ a : Dir, ((others a).filter (fun u => u.1 = a.1)).card = 1 := by
  decide +kernel

theorem axis_card_ne : ∀ a : Dir, ∀ i : Fin 4, i ≠ a.1 →
    ((others a).filter (fun u => u.1 = i)).card = 2 := by
  decide +kernel

/-- **Bhattacharjee's tilted-marginal leakage bound**, the constant: for every gauge `a`, every
direction `b` adjacent to `a` and every solution `y` of `(I - c A₇^{(a)}) y = e_b`,
`1ᵀ y = s(c) = (1 + c)/(1 - 4c - 6c²)` (whenever `1 - 4c - 6c² ≠ 0`). In particular
`1ᵀ (I - c A₇^{(a)})⁻¹ e_b` does not depend on the adjacent pair `(a, b)`. -/
theorem sum_eq_sval {c : ℚ} (hD : 1 - 4 * c - 6 * c ^ 2 ≠ 0) {a b : Dir} (hab : a.1 ≠ b.1)
    {y : Dir → ℚ} (hy : IsSol c a b y) : ∑ u ∈ others a, y u = sval c := by
  set Y := ∑ u ∈ others a, y u with hYdef
  set Q : Fin 4 → ℚ := fun i => ∑ u ∈ (others a).filter (fun u => u.1 = i), y u with hQdef
  have hcomp : ∀ t ∈ others a,
      ∑ u ∈ (others a).filter (fun u => u.1 ≠ t.1), y u = Y - Q t.1 := by
    intro t _
    have := Finset.sum_filter_add_sum_filter_not (others a) (fun u => u.1 = t.1) y
    simp only [hQdef]
    linarith
  have hb : b ∈ others a := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => hab (h ▸ rfl)⟩
  -- summing the equations over the directions of one axis
  have hax : ∀ i, Q i - ((others a).filter (fun u => u.1 = i)).card * (c * (Y - Q i)) =
      if b.1 = i then 1 else 0 := by
    intro i
    have hsum : ∑ t ∈ (others a).filter (fun u => u.1 = i), (y t - c * (Y - Q i)) =
        ∑ t ∈ (others a).filter (fun u => u.1 = i), (if t = b then (1 : ℚ) else 0) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have ht' := Finset.mem_filter.1 ht
      rw [← ht'.2, ← hcomp t ht'.1]
      exact hy t ht'.1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq'] at hsum
    by_cases hbi : b.1 = i
    · rw [if_pos (Finset.mem_filter.2 ⟨hb, hbi⟩)] at hsum
      rw [if_pos hbi]
      exact hsum
    · have hnm : b ∉ (others a).filter (fun u => u.1 = i) := fun h => hbi (Finset.mem_filter.1 h).2
      rw [if_neg hnm] at hsum
      rw [if_neg hbi]
      exact hsum
  have hA : Q a.1 * (1 + c) = c * Y := by
    have := hax a.1
    rw [axis_card_self, if_neg (Ne.symm hab)] at this
    push_cast at this
    linear_combination this
  have hB : ∀ i ∈ Finset.univ.erase a.1, Q i * (1 + 2 * c) = 2 * c * Y + if b.1 = i then 1 else 0 := by
    intro i hi
    have := hax i
    rw [axis_card_ne a i (Finset.ne_of_mem_erase hi)] at this
    push_cast at this
    linear_combination this
  have hY : Y = Q a.1 + ∑ i ∈ Finset.univ.erase a.1, Q i := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _), hYdef,
      ← Finset.sum_fiberwise (others a) (fun u => u.1) y]
  have hBsum : (∑ i ∈ Finset.univ.erase a.1, Q i) * (1 + 2 * c) = 6 * c * Y + 1 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl hB, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.sum_ite_eq,
      if_pos (Finset.mem_erase.2 ⟨Ne.symm hab, Finset.mem_univ _⟩)]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring
  rw [sval, eq_div_iff hD]
  linear_combination (1 + c) * (1 + 2 * c) * hY + (1 + 2 * c) * hA + (1 + c) * hBsum

/-- The single-star constant `γ̄(β_W) = c s(c) = c(1 + c)/(1 - 4c - 6c²)`, `c = β_W/4`. -/
def gammaBar (β : ℚ) : ℚ := β / 4 * sval (β / 4)

/-- `γ = c · 1ᵀ (I - c A₇^{(a)})⁻¹ e_b` for every adjacent pair `(a, b)` (the maximum over the
pairs in the definition of `s(c)` is attained at every pair). -/
theorem gamma_eq {β : ℚ} (hD : 1 - 4 * (β / 4) - 6 * (β / 4) ^ 2 ≠ 0) {a b : Dir}
    (hab : a.1 ≠ b.1) {y : Dir → ℚ} (hy : IsSol (β / 4) a b y) :
    β / 4 * ∑ u ∈ others a, y u = gammaBar β := by
  rw [sum_eq_sval hD hab hy, gammaBar]

theorem denom_pos {β : ℚ} (h0 : 0 ≤ β) (h1 : β ≤ 5615 / 10000) :
    0 < 1 - 4 * (β / 4) - 6 * (β / 4) ^ 2 := by nlinarith

/-- `γ̄` is nondecreasing on `[0, 0.5615]`. -/
theorem gammaBar_mono {β β' : ℚ} (h0 : 0 ≤ β) (hββ' : β ≤ β') (h1 : β' ≤ 5615 / 10000) :
    gammaBar β ≤ gammaBar β' := by
  have hD := denom_pos h0 (hββ'.trans h1)
  have hD' := denom_pos (h0.trans hββ') h1
  have e : ∀ x : ℚ, gammaBar x = x / 4 * (1 + x / 4) / (1 - 4 * (x / 4) - 6 * (x / 4) ^ 2) := by
    intro x; unfold gammaBar sval; ring
  rw [e, e, div_le_div_iff₀ hD hD']
  have hc : β / 4 * (1 + β / 4) ≤ β' / 4 * (1 + β' / 4) := by nlinarith
  have hDD : 1 - 4 * (β' / 4) - 6 * (β' / 4) ^ 2 ≤ 1 - 4 * (β / 4) - 6 * (β / 4) ^ 2 := by
    nlinarith
  calc β / 4 * (1 + β / 4) * (1 - 4 * (β' / 4) - 6 * (β' / 4) ^ 2)
      ≤ β' / 4 * (1 + β' / 4) * (1 - 4 * (β' / 4) - 6 * (β' / 4) ^ 2) :=
        mul_le_mul_of_nonneg_right hc hD'.le
    _ ≤ β' / 4 * (1 + β' / 4) * (1 - 4 * (β / 4) - 6 * (β / 4) ^ 2) :=
        mul_le_mul_of_nonneg_left hDD (by nlinarith)

/-- Corollary `cor:param`: `2γ < 1` for `0 ≤ β_W ≤ 5615/10⁴`. -/
theorem two_gamma_lt_one {β : ℚ} (h0 : 0 ≤ β) (h1 : β ≤ 5615 / 10000) : 2 * gammaBar β < 1 := by
  have := gammaBar_mono h0 h1 le_rfl
  have h : 2 * gammaBar (5615 / 10000) < 1 := by norm_num [gammaBar, sval]
  linarith

/-- Corollary `cor:param`: `2γ > 1` at `β_W = 5616/10⁴`. -/
theorem two_gamma_fails : 1 < 2 * gammaBar (5616 / 10000) := by norm_num [gammaBar, sval]

/-- The earlier leakage condition `13γ < 4` fails at `β_W = 0.4787`. -/
theorem old_leakage_fails : 1 < 13 / 4 * gammaBar (4787 / 10000) := by norm_num [gammaBar, sval]

/-- At `947/2000`: `γ ≤ 0.299233` and `13γ/4 ≤ 0.972506 < 1`. -/
theorem old_leakage_947 :
    gammaBar (947 / 2000) ≤ 299233 / 1000000 ∧ 13 / 4 * gammaBar (947 / 2000) ≤ 972506 / 1000000 := by
  norm_num [gammaBar, sval]

/-- At `47/100`: `γ ≤ 0.293644`, `13γ/4 ≤ 0.954341`; at `5615/10⁴`, `γ < 1/2`. -/
theorem gamma_values :
    gammaBar (47 / 100) ≤ 293644 / 1000000 ∧ 13 / 4 * gammaBar (47 / 100) ≤ 954341 / 1000000 ∧
      gammaBar (59 / 125) ≤ 296822 / 1000000 ∧ gammaBar (473 / 1000) ≤ 298427 / 1000000 := by
  norm_num [gammaBar, sval]

/-! ## The radius condition -/

/-- `M_r = 16 C(r+4, 4)`. -/
def Mr (r : ℕ) : ℚ := 16 * ((r + 1) * (r + 2) * (r + 3) * (r + 4) : ℚ) / 24

/-- `S_r = 16 C(r+3, 3)`. -/
def Sr (r : ℕ) : ℚ := 16 * ((r + 1) * (r + 2) * (r + 3) : ℚ) / 6

theorem choose_four (r : ℕ) : (r + 4).choose 4 * 24 = (r + 1) * (r + 2) * (r + 3) * (r + 4) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show 4 ≤ r + 4 by omega)
  rw [show r + 4 - 4 = r by omega] at h
  have hf : (r + 4).factorial = (r + 4) * (r + 3) * (r + 2) * (r + 1) * r.factorial := by
    simp only [Nat.factorial_succ]; ring
  rw [hf, show (4 : ℕ).factorial = 24 by rfl] at h
  have hr := Nat.factorial_pos r
  have : (r + 4).choose 4 * 24 * r.factorial =
      (r + 1) * (r + 2) * (r + 3) * (r + 4) * r.factorial := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_right hr this

theorem choose_three (r : ℕ) : (r + 3).choose 3 * 6 = (r + 1) * (r + 2) * (r + 3) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show 3 ≤ r + 3 by omega)
  rw [show r + 3 - 3 = r by omega] at h
  have hf : (r + 3).factorial = (r + 3) * (r + 2) * (r + 1) * r.factorial := by
    simp only [Nat.factorial_succ]; ring
  rw [hf, show (3 : ℕ).factorial = 6 by rfl] at h
  have hr := Nat.factorial_pos r
  have : (r + 3).choose 3 * 6 * r.factorial = (r + 1) * (r + 2) * (r + 3) * r.factorial := by
    rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_right hr this

theorem Mr_eq (r : ℕ) : Mr r = 16 * ((r + 4).choose 4 : ℚ) := by
  have h : ((r + 4).choose 4 : ℚ) * 24 = (r + 1) * (r + 2) * (r + 3) * (r + 4) := by
    exact_mod_cast choose_four r
  unfold Mr
  rw [← h]
  ring

theorem Sr_eq (r : ℕ) : Sr r = 16 * ((r + 3).choose 3 : ℚ) := by
  have h : ((r + 3).choose 3 : ℚ) * 6 = (r + 1) * (r + 2) * (r + 3) := by
    exact_mod_cast choose_three r
  unfold Sr
  rw [← h]
  ring

/-- `a = 4γ/(1 - 2γ)`. -/
def aConst (γ : ℚ) : ℚ := 4 * γ / (1 - 2 * γ)

/-- `λ = ε₀/(2a(M_r + 1))`. -/
def lam (γ ε₀ : ℚ) (r : ℕ) : ℚ := ε₀ / (2 * aConst γ * (Mr r + 1))

/-- The radius condition `2(1 + λa)L/λ + a/2 ≤ (r + 4)/4 - ε₀/(2 S_r)` for a leakage constant
`L`. -/
def Hcond (L γ ε₀ : ℚ) (r : ℕ) : Prop :=
  2 * (1 + lam γ ε₀ r * aConst γ) * L / lam γ ε₀ r + aConst γ / 2 ≤ (r + 4) / 4 - ε₀ / (2 * Sr r)

/-- Bhattacharjee's leakage constant `L'_r(t) = 196 γ β_W t^{-r}/(1 - 2γt)`. -/
def leakNew (γ β t : ℚ) (r : ℕ) : ℚ := 196 * γ * β / (t ^ r * (1 - 2 * γ * t))

/-- The earlier leakage constant `L_r = (4/5) γ (5/8)^r/(1 - 13γ/4)`. -/
def leakOld (γ : ℚ) (r : ℕ) : ℚ := 4 / 5 * γ * (5 / 8) ^ r / (1 - 13 / 4 * γ)

/-- `e² < 7.39`. -/
theorem exp_two_lt : Real.exp 2 < 739 / 100 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- The transfer-matrix gap `ϖ/(e² q_n n)`, `q_n = (2 + 1/n)⁴`, exceeds a rational `g` checked
with `e² < 7.39`. -/
theorem gap_lb {ϖ g : ℚ} {n : ℕ} (hϖ : 0 < ϖ) (hn : 0 < n)
    (h : g ≤ ϖ / (739 / 100 * (2 + 1 / (n : ℚ)) ^ 4 * n)) :
    (g : ℝ) < ϖ / (Real.exp 2 * (2 + 1 / (n : ℝ)) ^ 4 * n) := by
  have hq : (0 : ℝ) < (2 + 1 / (n : ℝ)) ^ 4 * n := by positivity
  have hϖ' : (0 : ℝ) < ϖ := by exact_mod_cast hϖ
  have hcast : (g : ℝ) ≤ ϖ / (739 / 100 * (2 + 1 / (n : ℝ)) ^ 4 * n) := by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    exact this
  refine lt_of_le_of_lt hcast ?_
  rw [mul_assoc, mul_assoc]
  apply div_lt_div_of_pos_left hϖ' (mul_pos (Real.exp_pos 2) hq)
  exact mul_lt_mul_of_pos_right exp_two_lt hq

/-! ## Rows of the transfer table with `2γ < 1` -/

/-- The row `β̄ = 0.4735`, `ε₀ = 3·10⁻⁴`, `t = 1.637`: `2γt < 1`, the radius condition holds at
`r = 64` and fails at `r = 63`, and `ϖ = ε₀/(2n⁴) ≥ 4.94·10⁻¹³`, gap `> 3.11·10⁻¹⁷`, `n = 132`. -/
theorem g2_row_4735 :
    2 * gammaBar (4735 / 10000) * (1637 / 1000) < 1 ∧
    Hcond (leakNew (gammaBar (4735 / 10000)) (4735 / 10000) (1637 / 1000) 64)
      (gammaBar (4735 / 10000)) (3 / 10000) 64 ∧
    ¬ Hcond (leakNew (gammaBar (4735 / 10000)) (4735 / 10000) (1637 / 1000) 63)
      (gammaBar (4735 / 10000)) (3 / 10000) 63 ∧
    (494 / 10 ^ 15 : ℚ) ≤ 3 / 10000 / (2 * 132 ^ 4) ∧
    ((311 / 10 ^ 19 : ℚ) : ℝ) < ((3 / 10000 / (2 * 132 ^ 4) : ℚ) : ℝ) /
      (Real.exp 2 * (2 + 1 / ((132 : ℕ) : ℝ)) ^ 4 * ((132 : ℕ) : ℝ)) := by
  refine ⟨by norm_num [gammaBar, sval], by norm_num [Hcond, leakNew, lam, aConst, Mr, Sr, gammaBar, sval],
    by norm_num [Hcond, leakNew, lam, aConst, Mr, Sr, gammaBar, sval], by norm_num, ?_⟩
  exact gap_lb (by norm_num) (by norm_num) (by norm_num)

/-- The row `β̄ = 0.4787` (where `13γ < 4` fails), `ε₀ = 10⁻²`, `t = 1.593`: the radius condition
holds at `r = 60` and fails at `r = 59`; `n = 124`, `ϖ ≥ 2.11·10⁻¹¹`, gap `> 1.41·10⁻¹⁵`. -/
theorem g2_row_4787 :
    2 * gammaBar (4787 / 10000) * (1593 / 1000) < 1 ∧
    Hcond (leakNew (gammaBar (4787 / 10000)) (4787 / 10000) (1593 / 1000) 60)
      (gammaBar (4787 / 10000)) (1 / 100) 60 ∧
    ¬ Hcond (leakNew (gammaBar (4787 / 10000)) (4787 / 10000) (1593 / 1000) 59)
      (gammaBar (4787 / 10000)) (1 / 100) 59 ∧
    (211 / 10 ^ 13 : ℚ) ≤ 1 / 100 / (2 * 124 ^ 4) ∧
    ((141 / 10 ^ 17 : ℚ) : ℝ) < ((1 / 100 / (2 * 124 ^ 4) : ℚ) : ℝ) /
      (Real.exp 2 * (2 + 1 / ((124 : ℕ) : ℝ)) ^ 4 * ((124 : ℕ) : ℝ)) := by
  refine ⟨by norm_num [gammaBar, sval], by norm_num [Hcond, leakNew, lam, aConst, Mr, Sr, gammaBar, sval],
    by norm_num [Hcond, leakNew, lam, aConst, Mr, Sr, gammaBar, sval], by norm_num, ?_⟩
  exact gap_lb (by norm_num) (by norm_num) (by norm_num)

/-- The row `β̄ = 1/2`, `ε₀ = 10⁻²`, `t = 1.422`: the radius condition holds at `r = 85` and fails
at `r = 84`; `n = 174`, `ϖ ≥ 5.45·10⁻¹²`, gap `> 2.62·10⁻¹⁶`. -/
theorem g2_row_half :
    2 * gammaBar (1 / 2) * (1422 / 1000) < 1 ∧
    Hcond (leakNew (gammaBar (1 / 2)) (1 / 2) (1422 / 1000) 85) (gammaBar (1 / 2)) (1 / 100) 85 ∧
    ¬ Hcond (leakNew (gammaBar (1 / 2)) (1 / 2) (1422 / 1000) 84) (gammaBar (1 / 2)) (1 / 100) 84 ∧
    (545 / 10 ^ 14 : ℚ) ≤ 1 / 100 / (2 * 174 ^ 4) ∧
    ((262 / 10 ^ 18 : ℚ) : ℝ) < ((1 / 100 / (2 * 174 ^ 4) : ℚ) : ℝ) /
      (Real.exp 2 * (2 + 1 / ((174 : ℕ) : ℝ)) ^ 4 * ((174 : ℕ) : ℝ)) := by
  refine ⟨by norm_num [gammaBar, sval], by norm_num [Hcond, leakNew, lam, aConst, Mr, Sr, gammaBar, sval],
    by norm_num [Hcond, leakNew, lam, aConst, Mr, Sr, gammaBar, sval], by norm_num, ?_⟩
  exact gap_lb (by norm_num) (by norm_num) (by norm_num)

set_option exponentiation.threshold 1000 in
/-- The row `β̄ = 0.55`, `ε₀ = 10⁻²`, `t = 1.074`: the radius condition holds at `r = 554` and fails
at `r = 553`; `n = 1112`, `ϖ ≥ 3.27·10⁻¹⁵`, gap `> 2.48·10⁻²⁰`. -/
theorem g2_row_055 :
    2 * gammaBar (55 / 100) * (1074 / 1000) < 1 ∧
    Hcond (leakNew (gammaBar (55 / 100)) (55 / 100) (1074 / 1000) 554) (gammaBar (55 / 100))
      (1 / 100) 554 ∧
    ¬ Hcond (leakNew (gammaBar (55 / 100)) (55 / 100) (1074 / 1000) 553) (gammaBar (55 / 100))
      (1 / 100) 553 ∧
    (327 / 10 ^ 17 : ℚ) ≤ 1 / 100 / (2 * 1112 ^ 4) ∧
    ((248 / 10 ^ 22 : ℚ) : ℝ) < ((1 / 100 / (2 * 1112 ^ 4) : ℚ) : ℝ) /
      (Real.exp 2 * (2 + 1 / ((1112 : ℕ) : ℝ)) ^ 4 * ((1112 : ℕ) : ℝ)) := by
  refine ⟨by norm_num [gammaBar, sval], by norm_num [Hcond, leakNew, lam, aConst, Mr, Sr, gammaBar, sval],
    by norm_num [Hcond, leakNew, lam, aConst, Mr, Sr, gammaBar, sval], by norm_num, ?_⟩
  exact gap_lb (by norm_num) (by norm_num) (by norm_num)

/-! ## The rows of the block Poincaré inequality up to `β_W = 0.4735` -/

/-- Corollary `tg:cor:gap` at `47/100`: `13γ/4 < 1`, `M₄₃ = 2853840`, `S₄₃ = 242880`, the radius
condition with the earlier leakage constant holds at `r = 43` (and fails at `42`) with
`ε₀ = 1/25`; `BP(90, 3.04·10⁻¹⁰)` and gap `> 2.80·10⁻¹⁴`. -/
theorem tg_row_47 :
    13 / 4 * gammaBar (47 / 100) < 1 ∧ Mr 43 = 2853840 ∧ Sr 43 = 242880 ∧
    Hcond (leakOld (gammaBar (47 / 100)) 43) (gammaBar (47 / 100)) (1 / 25) 43 ∧
    ¬ Hcond (leakOld (gammaBar (47 / 100)) 42) (gammaBar (47 / 100)) (1 / 25) 42 ∧
    (304 / 10 ^ 12 : ℚ) ≤ 1 / 25 / (2 * 90 ^ 4) ∧
    ((280 / 10 ^ 16 : ℚ) : ℝ) < ((1 / 25 / (2 * 90 ^ 4) : ℚ) : ℝ) /
      (Real.exp 2 * (2 + 1 / ((90 : ℕ) : ℝ)) ^ 4 * ((90 : ℕ) : ℝ)) := by
  refine ⟨by norm_num [gammaBar, sval], by norm_num [Mr], by norm_num [Sr],
    by norm_num [Hcond, leakOld, lam, aConst, Mr, Sr, gammaBar, sval],
    by norm_num [Hcond, leakOld, lam, aConst, Mr, Sr, gammaBar, sval], by norm_num, ?_⟩
  exact gap_lb (by norm_num) (by norm_num) (by norm_num)

/-- Corollary `tg:cor:gap` at `59/125`: `r = 45`, `ε₀ = 1/50`, `M₄₅ = 3390016`, `S₄₅ = 276736`;
`BP(94, 1.28·10⁻¹⁰)` and gap `> 1.12·10⁻¹⁴`. -/
theorem tg_row_59_125 :
    13 / 4 * gammaBar (59 / 125) < 1 ∧ Mr 45 = 3390016 ∧ Sr 45 = 276736 ∧
    Hcond (leakOld (gammaBar (59 / 125)) 45) (gammaBar (59 / 125)) (1 / 50) 45 ∧
    ¬ Hcond (leakOld (gammaBar (59 / 125)) 44) (gammaBar (59 / 125)) (1 / 50) 44 ∧
    (128 / 10 ^ 12 : ℚ) ≤ 1 / 50 / (2 * 94 ^ 4) ∧
    ((112 / 10 ^ 16 : ℚ) : ℝ) < ((1 / 50 / (2 * 94 ^ 4) : ℚ) : ℝ) /
      (Real.exp 2 * (2 + 1 / ((94 : ℕ) : ℝ)) ^ 4 * ((94 : ℕ) : ℝ)) := by
  refine ⟨by norm_num [gammaBar, sval], by norm_num [Mr], by norm_num [Sr],
    by norm_num [Hcond, leakOld, lam, aConst, Mr, Sr, gammaBar, sval],
    by norm_num [Hcond, leakOld, lam, aConst, Mr, Sr, gammaBar, sval], by norm_num, ?_⟩
  exact gap_lb (by norm_num) (by norm_num) (by norm_num)

/-- Corollary `tg:cor:gap` at `473/1000`: `r = 47`, `ε₀ = 9/1000`, `M₄₇ = 3998400`,
`S₄₇ = 313600`; `BP(98, 4.87·10⁻¹¹)` and gap `> 4.12·10⁻¹⁵`. -/
theorem tg_row_473 :
    13 / 4 * gammaBar (473 / 1000) < 1 ∧ Mr 47 = 3998400 ∧ Sr 47 = 313600 ∧
    Hcond (leakOld (gammaBar (473 / 1000)) 47) (gammaBar (473 / 1000)) (9 / 1000) 47 ∧
    ¬ Hcond (leakOld (gammaBar (473 / 1000)) 46) (gammaBar (473 / 1000)) (9 / 1000) 46 ∧
    (487 / 10 ^ 13 : ℚ) ≤ 9 / 1000 / (2 * 98 ^ 4) ∧
    ((412 / 10 ^ 17 : ℚ) : ℝ) < ((9 / 1000 / (2 * 98 ^ 4) : ℚ) : ℝ) /
      (Real.exp 2 * (2 + 1 / ((98 : ℕ) : ℝ)) ^ 4 * ((98 : ℕ) : ℝ)) := by
  refine ⟨by norm_num [gammaBar, sval], by norm_num [Mr], by norm_num [Sr],
    by norm_num [Hcond, leakOld, lam, aConst, Mr, Sr, gammaBar, sval],
    by norm_num [Hcond, leakOld, lam, aConst, Mr, Sr, gammaBar, sval], by norm_num, ?_⟩
  exact gap_lb (by norm_num) (by norm_num) (by norm_num)

/-- Corollary `tg:cor:gap` at `947/2000`: `r = 56`, `ε₀ = 3/10⁴`, `M₅₆ = 7802160`,
`S₅₆ = 520144`; `BP(116, 8.28·10⁻¹³)` and gap `> 5.93·10⁻¹⁷`. -/
theorem tg_row_947 :
    13 / 4 * gammaBar (947 / 2000) < 1 ∧ Mr 56 = 7802160 ∧ Sr 56 = 520144 ∧
    Hcond (leakOld (gammaBar (947 / 2000)) 56) (gammaBar (947 / 2000)) (3 / 10000) 56 ∧
    ¬ Hcond (leakOld (gammaBar (947 / 2000)) 55) (gammaBar (947 / 2000)) (3 / 10000) 55 ∧
    (828 / 10 ^ 15 : ℚ) ≤ 3 / 10000 / (2 * 116 ^ 4) ∧
    ((593 / 10 ^ 19 : ℚ) : ℝ) < ((3 / 10000 / (2 * 116 ^ 4) : ℚ) : ℝ) /
      (Real.exp 2 * (2 + 1 / ((116 : ℕ) : ℝ)) ^ 4 * ((116 : ℕ) : ℝ)) := by
  refine ⟨by norm_num [gammaBar, sval], by norm_num [Mr], by norm_num [Sr],
    by norm_num [Hcond, leakOld, lam, aConst, Mr, Sr, gammaBar, sval],
    by norm_num [Hcond, leakOld, lam, aConst, Mr, Sr, gammaBar, sval], by norm_num, ?_⟩
  exact gap_lb (by norm_num) (by norm_num) (by norm_num)

end YangMills.Bhattacharjee.Transfer
