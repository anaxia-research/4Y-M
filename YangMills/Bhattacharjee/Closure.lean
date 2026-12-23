import Mathlib

/-!
# Bhattacharjee's closure theorem: the elementary-analytic and finite parts

Section "Bhattacharjee's closure theorem" of the paper joins the strong chart
`(β_S, T_S) = (4507/10⁴, 645795)` to every larger coupling by one integral of a rate `κ`. This
module formalises the parts of that section that are real analysis of one variable, finite sums
and exact arithmetic. The spectral input (the slice operator, analytic perturbation theory, the
strong end and the zero-one law of the pressure) is proved in the paper and enters here only
through hypotheses on abstract functions.

* `tangent_iff_integral` : Bhattacharjee's closure theorem, part (i), and Theorem
  `cl:thm:crossing` (a) ⇔ (c) for one branch: for `g` continuous on `[a, c]`, differentiable on
  `(a, c)` with integrable derivative and `κ` integrable, the tangent bound `g' ≥ -κ` almost
  everywhere is equivalent to `g b - g b' ≤ ∫_b^{b'} κ` for all `a ≤ b ≤ b' ≤ c`. Applied to
  `g = log mᵢ` along a branch this is "tangent and integral are equivalent".
* `exp_mul_monotoneOn_iff` : Theorem `cl:thm:crossing` (b) ⇔ (c): `e^Λ m` is nondecreasing iff
  `log m b - log m b' ≤ Λ b' - Λ b`.
* `level_lower_bound` : the last sentence of part (i), `m(β) ≥ m(β_S) e^{-Λ(β)}`.
* `orderStat`, `orderStat_monotoneOn`, `orderStat_scale`, `card_lt_orderStat_le` : an order
  statistic of finitely many nondecreasing functions is nondecreasing, a termwise factor `c ≥ 0`
  passes to every order statistic, and at most `k` values lie below the `(k+1)`-st smallest (the
  steps of the proofs of Theorem `cl:thm:crossing` and of Bhattacharjee's electric level cutoff,
  Theorem `cl:thm:electric`, that turn branches into ordered levels).
* `Xfin`, `tradeoff`, `Xfin_antitone`, `tradeoff_rung` : Bhattacharjee's characteristic tradeoff,
  Lemma `cl:lem:tradeoff`, for finitely many levels: `X_{s,b'}(t) ≤ X_{s,b}(e^{-η} t)`, and
  `X_{s,b'}(2T) ≤ X_{s,b}(T)` when `η ≤ log 2`.
* `endterm_clutch` : Bhattacharjee's end-term clutch, Theorem `cl:thm:endterm` (a), the identity
  `Σ_{k<N} δ_k = X_top - X_bot`.
* `rungCount`, `rungCount_spec`, `rungs_exist` : the rung count `N(β) = max {1, ⌈Λ(β)/log 2⌉}` and
  the rungs `β_N = β_S < β_{N-1} < ⋯ < β_0 = β` with `Λ(β_k) - Λ(β_{k+1}) ≤ log 2` of the proof of
  part (iii).
* `dReq`, `dReq_iff_rpow`, `dN`, `dN_eq_ceil`, `dN_one`, …, `dN_ten`, `dN_mono`,
  `two_pow_mul_dN_strictMono` : the duration `d_N = ⌈2(N log 27 + log 128)/log(63/32)⌉`, the least
  integer with `27^N u^{d_N/2}/64 ≤ 1/8192`, `u = 32/63`, its values `25, 34, 44, 54, 63, 73, 112`
  at `N = 1, …, 6, 10`, and the monotonicity of `N ↦ 2^N d_N`.
* `chain_le`, `closure_chain`, `closure_iii` : the chaining inequality of part (iii):
  rung inequalities `X(2T_k; β_k) ≤ 27 X(T_k; β_{k+1})` and the strong end
  `X(d_N T_S; β_S) < u^{d_N/2}/64` give `X(2^N d_N T_S; β) < 1/8192`.
* `clutch_threshold`, `first_arm` : `u^{13/2}/64 < 1/4160` (Theorem `cl:thm:endterm` (b)) and
  `2 · 25 · 645795 = 32289750` (the first arm of the table of conditional charts).

The theorem is distinct from Lockwood's closure theorem at a partial star
(`PartialStarClosure.lean`) and from the closure conjecture (`ClosureConjecture.lean`).
-/

namespace YangMills.Bhattacharjee.Closure

open MeasureTheory Set Filter Topology

/-! ## Part (i): tangent and integral -/

/-- A function that is monotone on `[a, c]` and differentiable at an interior point has a
nonnegative derivative there. -/
theorem deriv_nonneg_of_monotoneOn_Icc {h : ℝ → ℝ} {d a c x : ℝ} (hac : a ≤ c)
    (hm : MonotoneOn h (Icc a c)) (hx : x ∈ Ioo a c) (hd : HasDerivAt h d x) : 0 ≤ d := by
  set p : ℝ → ℝ := fun y => max a (min y c) with hp
  have hpI : ∀ y, p y ∈ Icc a c := fun y => ⟨le_max_left _ _, max_le hac (min_le_right _ _)⟩
  have hpm : Monotone p := fun y y' hyy' => max_le_max le_rfl (min_le_min hyy' le_rfl)
  have hmono : Monotone (h ∘ p) := fun y y' hyy' => hm (hpI y) (hpI y') (hpm hyy')
  have heq : (h ∘ p) =ᶠ[𝓝 x] h := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp only [Function.comp, hp, min_eq_left hy.2.le, max_eq_right hy.1.le]
  exact (hd.congr_of_eventuallyEq heq).nonneg_of_monotone hmono

/-- **Bhattacharjee's closure theorem, part (i)** (and Theorem `cl:thm:crossing`, (a) ⇔ (c), for
one branch), in abstract form. Let `g` be continuous on `[a, c]` and differentiable on `(a, c)` with
interval-integrable derivative `g'`, and let `κ` be interval integrable. Then the tangent bound
`-κ ≤ g'` almost everywhere on `[a, c]` holds if and only if, for all `a ≤ b ≤ b' ≤ c`,
`g b - g b' ≤ ∫_b^{b'} κ`.

For `g = log mᵢ` along an analytic branch of a level, `-g' ≤ κ` is the level condition
`(L_κ)` (Remark `cl:rem:tangent`) and the right side is the integral bound of part (i). The passage
from branches to the ordered levels through crossings, and the spectral theory behind the
branches, are proved in the paper and are not formalised here; see `orderStat_monotoneOn` for the
order-statistic step. -/
theorem tangent_iff_integral {g g' κ : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c)
    (hcont : ContinuousOn g (Icc a c)) (hder : ∀ x ∈ Ioo a c, HasDerivAt g (g' x) x)
    (hg' : IntervalIntegrable g' volume a c) (hκ : IntervalIntegrable κ volume a c) :
    (∀ᵐ v, v ∈ Icc a c → -κ v ≤ g' v) ↔
      ∀ b b', a ≤ b → b ≤ b' → b' ≤ c → g b - g b' ≤ ∫ v in b..b', κ v := by
  constructor
  · intro h b b' hb hbb' hb'
    have hIcc : Icc b b' ⊆ Icc a c := Icc_subset_Icc hb hb'
    have hint : ∀ {f : ℝ → ℝ}, IntervalIntegrable f volume a c → IntervalIntegrable f volume b b' :=
      fun hf => hf.mono_set (by
        rw [uIcc_of_le hac, uIcc_of_le hbb']; exact hIcc)
    have hftc : ∫ v in b..b', g' v = g b' - g b :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbb' (hcont.mono hIcc)
        (fun x hx => hder x ⟨lt_of_le_of_lt hb hx.1, lt_of_lt_of_le hx.2 hb'⟩) (hint hg')
    have hae : (fun v => -κ v) ≤ᵐ[volume.restrict (Icc b b')] g' := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      exact h.mono fun v hv hvb => hv (hIcc hvb)
    have hmono := intervalIntegral.integral_mono_ae_restrict hbb' (hint hκ).neg (hint hg') hae
    simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hmono
    rw [hftc] at hmono
    linarith
  · intro h
    have hL := hκ.ae_hasDerivAt_integral
    have ha : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
    have hc : ∀ᵐ x : ℝ, x ≠ c := by simp [ae_iff, measure_singleton]
    filter_upwards [hL, ha, hc] with x hx hxa hxc hxI
    have hxIoo : x ∈ Ioo a c := ⟨lt_of_le_of_ne hxI.1 (Ne.symm hxa), lt_of_le_of_ne hxI.2 hxc⟩
    have haI : a ∈ uIcc a c := by rw [uIcc_of_le hac]; exact ⟨le_rfl, hac⟩
    have hxu : x ∈ uIcc a c := by rw [uIcc_of_le hac]; exact hxI
    have hdΛ := hx hxu a haI
    set H : ℝ → ℝ := fun y => g y + ∫ t in a..y, κ t with hH
    have hdH : HasDerivAt H (g' x + κ x) x := (hder x hxIoo).add hdΛ
    have hmH : MonotoneOn H (Icc a c) := by
      intro y hy y' hy' hyy'
      have hiy : IntervalIntegrable κ volume a y :=
        hκ.mono_set (by rw [uIcc_of_le hac, uIcc_of_le hy.1]; exact Icc_subset_Icc le_rfl hy.2)
      have hiy' : IntervalIntegrable κ volume a y' :=
        hκ.mono_set (by rw [uIcc_of_le hac, uIcc_of_le hy'.1]; exact Icc_subset_Icc le_rfl hy'.2)
      have hsplit : (∫ t in a..y', κ t) - ∫ t in a..y, κ t = ∫ t in y..y', κ t :=
        intervalIntegral.integral_interval_sub_left hiy' hiy
      have := h y y' hy.1 hyy' hy'.2
      simp only [hH]
      linarith
    have := deriv_nonneg_of_monotoneOn_Icc hac hmH hxIoo hdH
    linarith

/-- Theorem `cl:thm:crossing`, (b) ⇔ (c): for a positive function `m` and any `Λ`, the function
`e^Λ m` is nondecreasing on a set `J` if and only if `log m b - log m b' ≤ Λ b' - Λ b` for all
`b ≤ b'` in `J`. With `Λ = ∫ κ` the right side is the integral bound. -/
theorem exp_mul_monotoneOn_iff {m Λ : ℝ → ℝ} {J : Set ℝ} (hm : ∀ v ∈ J, 0 < m v) :
    MonotoneOn (fun v => Real.exp (Λ v) * m v) J ↔
      ∀ b ∈ J, ∀ b' ∈ J, b ≤ b' → Real.log (m b) - Real.log (m b') ≤ Λ b' - Λ b := by
  have key : ∀ b ∈ J, ∀ b' ∈ J,
      (Real.exp (Λ b) * m b ≤ Real.exp (Λ b') * m b' ↔
        Real.log (m b) - Real.log (m b') ≤ Λ b' - Λ b) := by
    intro b hb b' hb'
    have h1 := hm b hb
    have h2 := hm b' hb'
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos _).ne' h1.ne', Real.log_mul (Real.exp_pos _).ne' h2.ne',
      Real.log_exp, Real.log_exp]
    constructor <;> intro h <;> linarith
  constructor
  · intro h b hb b' hb' hbb'
    exact (key b hb b' hb').1 (h hb hb' hbb')
  · intro h b hb b' hb' hbb'
    exact (key b hb b' hb').2 (h b hb b' hb' hbb')

/-- The last sentence of part (i): the integral bound between `β_S` and `β` gives
`m(β) ≥ m(β_S) e^{-Λ(β)}`. -/
theorem level_lower_bound {mS m Λ : ℝ} (hS : 0 < mS) (hm : 0 < m)
    (h : Real.log mS - Real.log m ≤ Λ) : mS * Real.exp (-Λ) ≤ m := by
  have : Real.log (mS * Real.exp (-Λ)) ≤ Real.log m := by
    rw [Real.log_mul hS.ne' (Real.exp_pos _).ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff (by positivity) hm).1 this

/-! ## Order statistics -/

/-- The `(k+1)`-st smallest of the values `x i`, `i ∈ ι`, counted with multiplicity: the least,
over the sets `S` of `k + 1` indices, of the largest value on `S`. Defined when `k < #ι`. -/
noncomputable def orderStat {ι : Type*} [Fintype ι] (k : ℕ) (hk : k < Fintype.card ι)
    (x : ι → ℝ) : ℝ :=
  (Finset.univ.powersetCard (k + 1)).inf'
    (Finset.powersetCard_nonempty.2 (by simpa using Nat.succ_le_of_lt hk))
    (fun S => if hS : S.Nonempty then S.sup' hS x else 0)

/-- The order statistic is at most the largest value on any set of `k + 1` indices. -/
theorem orderStat_le_sup' {ι : Type*} [Fintype ι] (k : ℕ) (hk : k < Fintype.card ι)
    (x : ι → ℝ) {S : Finset ι} (hS : S ∈ Finset.univ.powersetCard (k + 1)) (hSne : S.Nonempty) :
    orderStat k hk x ≤ S.sup' hSne x := by
  unfold orderStat
  refine (Finset.inf'_le _ hS).trans ?_
  rw [dif_pos hSne]

/-- A termwise inequality `c · x ≤ y` with `c ≥ 0` passes to every order statistic. -/
theorem orderStat_scale {ι : Type*} [Fintype ι] (k : ℕ) (hk : k < Fintype.card ι)
    {x y : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, c * x i ≤ y i) :
    c * orderStat k hk x ≤ orderStat k hk y := by
  have key : ∀ S ∈ Finset.univ.powersetCard (k + 1),
      c * orderStat k hk x ≤ (if hS : S.Nonempty then S.sup' hS y else 0) := by
    intro S hS
    have hSne : S.Nonempty := by
      rw [Finset.mem_powersetCard] at hS
      exact Finset.card_pos.1 (by omega)
    rw [dif_pos hSne]
    obtain ⟨j, hj, hjx⟩ := Finset.exists_mem_eq_sup' hSne x
    calc c * orderStat k hk x ≤ c * S.sup' hSne x :=
          mul_le_mul_of_nonneg_left (orderStat_le_sup' k hk x hS hSne) hc
      _ = c * x j := by rw [hjx]
      _ ≤ y j := h j
      _ ≤ S.sup' hSne y := Finset.le_sup' y hj
  exact Finset.le_inf' _ _ key

/-- Pointwise monotonicity of the order statistics. -/
theorem orderStat_mono {ι : Type*} [Fintype ι] (k : ℕ) (hk : k < Fintype.card ι)
    {x y : ι → ℝ} (h : ∀ i, x i ≤ y i) : orderStat k hk x ≤ orderStat k hk y := by
  simpa using orderStat_scale k hk zero_le_one (fun i => by simpa using h i)

/-- An order statistic of finitely many nondecreasing functions is nondecreasing (proof of
Theorem `cl:thm:crossing`, (a) ⇒ (b), and of Theorem `cl:thm:electric`). -/
theorem orderStat_monotoneOn {ι : Type*} [Fintype ι] (k : ℕ) (hk : k < Fintype.card ι)
    {f : ι → ℝ → ℝ} {J : Set ℝ} (hf : ∀ i, MonotoneOn (f i) J) :
    MonotoneOn (fun v => orderStat k hk (fun i => f i v)) J :=
  fun _ hb _ hb' hbb' => orderStat_mono k hk (fun i => hf i hb hb' hbb')

/-- At most `k` values lie strictly below the `(k+1)`-st smallest value. -/
theorem card_lt_orderStat_le {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (hk : k < Fintype.card ι) (x : ι → ℝ) :
    (Finset.univ.filter (fun i => x i < orderStat k hk x)).card ≤ k := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hcon)
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have hmem : S ∈ Finset.univ.powersetCard (k + 1) :=
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hScard⟩
  obtain ⟨j, hj, hjx⟩ := Finset.exists_mem_eq_sup' hSne x
  have hle : orderStat k hk x ≤ S.sup' hSne x := orderStat_le_sup' k hk x hmem hSne
  have hlt : x j < orderStat k hk x := (Finset.mem_filter.1 (hSsub hj)).2
  rw [hjx] at hle
  exact lt_irrefl _ (lt_of_lt_of_le hlt hle)

/-! ## Bhattacharjee's characteristic tradeoff -/

/-- The normalised pressure `X_{s,b}(t) = log Σ_{i ≥ 0} r_i^t` of finitely many levels
`m i = log(λ₀/λᵢ)`, `i ≥ 1` (`r₀ = 1`, `rᵢ = e^{-mᵢ}`). -/
noncomputable def Xfin {ι : Type*} [Fintype ι] (m : ι → ℝ) (t : ℝ) : ℝ :=
  Real.log (1 + ∑ i, Real.exp (-(t * m i)))

theorem Xfin_mono_sum {ι : Type*} [Fintype ι] {m m' : ι → ℝ} {t t' : ℝ}
    (h : ∀ i, Real.exp (-(t' * m' i)) ≤ Real.exp (-(t * m i))) : Xfin m' t' ≤ Xfin m t := by
  unfold Xfin
  have h0 : 0 ≤ ∑ i, Real.exp (-(t' * m' i)) := Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le)
  refine Real.log_le_log (by linarith) ?_
  have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  linarith

/-- **Bhattacharjee's characteristic tradeoff** (Lemma `cl:lem:tradeoff`, first statement, for
finitely many levels): if `m' i ≥ e^{-η} m i` for every level, then
`X_{s,b'}(t) ≤ X_{s,b}(e^{-η} t)` for every `t ≥ 0`. -/
theorem tradeoff {ι : Type*} [Fintype ι] {m m' : ι → ℝ} {η t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i, Real.exp (-η) * m i ≤ m' i) : Xfin m' t ≤ Xfin m (Real.exp (-η) * t) := by
  refine Xfin_mono_sum (fun i => Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_left (h i) ht
  nlinarith

/-- `t ↦ X_{s,b}(t)` is nonincreasing (all levels are nonnegative). -/
theorem Xfin_antitone {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {t t' : ℝ}
    (htt' : t ≤ t') : Xfin m t' ≤ Xfin m t :=
  Xfin_mono_sum (fun i => Real.exp_le_exp.2 (by nlinarith [hm i]))

/-- The rung of Lemma `cl:lem:tradeoff`: if `m' i ≥ e^{-η} m i` with `η ≤ log 2` and the levels are
nonnegative, then `X_{s,b'}(2T) ≤ X_{s,b}(T)`: a passage through couplings with `∫ κ ≤ log 2` is
paid by one doubling of the time. (The factor `27` of convex elongation is proved in the paper.) -/
theorem tradeoff_rung {ι : Type*} [Fintype ι] {m m' : ι → ℝ} (hm : ∀ i, 0 ≤ m i) {η T : ℝ}
    (hT : 0 ≤ T) (hη : η ≤ Real.log 2) (h : ∀ i, Real.exp (-η) * m i ≤ m' i) :
    Xfin m' (2 * T) ≤ Xfin m T := by
  refine (tradeoff (by linarith) h).trans (Xfin_antitone hm ?_)
  have h2 : (1 : ℝ) / 2 ≤ Real.exp (-η) := by
    rw [show (1 : ℝ) / 2 = Real.exp (-Real.log 2) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
    exact Real.exp_le_exp.2 (by linarith)
  nlinarith

/-! ## Bhattacharjee's end-term clutch -/

/-- **Bhattacharjee's end-term clutch**, Theorem `cl:thm:endterm` (a), the identity: with
`T_k = 2^{N-k-1} ν T_S` and the defects `δ_k = X(2T_k; β_k) - X(T_k; β_{k+1})`,
`Σ_{k<N} δ_k = X(2^N ν T_S; β_0) - X(ν T_S; β_N) = X_top - X_bot`, for every function `X` and
every sequence of couplings. -/
theorem endterm_clutch (X : ℕ → ℝ → ℝ) (β : ℕ → ℝ) (N ν TS : ℕ) :
    ∑ k ∈ Finset.range N,
        (X (2 * (2 ^ (N - k - 1) * ν * TS)) (β k) - X (2 ^ (N - k - 1) * ν * TS) (β (k + 1))) =
      X (2 ^ N * ν * TS) (β 0) - X (ν * TS) (β N) := by
  set a : ℕ → ℝ := fun k => X (2 ^ (N - k) * ν * TS) (β k) with ha
  have hterm : ∀ k ∈ Finset.range N,
      X (2 * (2 ^ (N - k - 1) * ν * TS)) (β k) - X (2 ^ (N - k - 1) * ν * TS) (β (k + 1)) =
        a k - a (k + 1) := by
    intro k hk
    have hk' : k < N := Finset.mem_range.1 hk
    have h1 : 2 * (2 ^ (N - k - 1) * ν * TS) = 2 ^ (N - k) * ν * TS := by
      obtain ⟨j, hj⟩ : ∃ j, N - k = j + 1 := ⟨N - k - 1, by omega⟩
      have hj' : N - k - 1 = j := by omega
      rw [hj', hj, pow_succ]; ring
    have h2 : N - (k + 1) = N - k - 1 := by omega
    simp only [ha, h1, h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']
  simp [ha]

/-! ## The rung count and the rungs -/

/-- The rung count `N(β) = max {1, ⌈Λ(β)/log 2⌉}` of Bhattacharjee's closure theorem. -/
noncomputable def rungCount (Λ : ℝ) : ℕ := max 1 ⌈Λ / Real.log 2⌉₊

/-- `N ≥ 1`, `Λ ≤ N log 2`, and `(N - 1) log 2 < Λ` when `N ≥ 2`. -/
theorem rungCount_spec (Λ : ℝ) :
    1 ≤ rungCount Λ ∧ Λ ≤ rungCount Λ * Real.log 2 ∧
      (2 ≤ rungCount Λ → ((rungCount Λ : ℝ) - 1) * Real.log 2 < Λ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · have h1 : Λ / Real.log 2 ≤ (⌈Λ / Real.log 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Λ / Real.log 2⌉₊ : ℝ) ≤ rungCount Λ := by
      exact_mod_cast le_max_right _ _
    have := (div_le_iff₀ hl).1 (h1.trans h2)
    linarith
  · intro h2
    have hN : rungCount Λ = ⌈Λ / Real.log 2⌉₊ := by
      unfold rungCount at h2 ⊢
      rcases le_total 1 ⌈Λ / Real.log 2⌉₊ with h | h
      · exact max_eq_right h
      · rw [max_eq_left h] at h2; omega
    have hpos : 0 < ⌈Λ / Real.log 2⌉₊ := by omega
    have hlt : ((⌈Λ / Real.log 2⌉₊ : ℕ) : ℝ) < Λ / Real.log 2 + 1 := Nat.ceil_lt_add_one (by
      by_contra hneg
      rw [not_le] at hneg
      have : ⌈Λ / Real.log 2⌉₊ = 0 := Nat.ceil_eq_zero.2 hneg.le
      omega)
    have hx : ((⌈Λ / Real.log 2⌉₊ : ℝ) - 1) < Λ / Real.log 2 := by linarith
    rw [hN]
    exact (lt_div_iff₀ hl).1 hx

/-- The rungs of the proof of part (iii): for a continuous nondecreasing `Λ` on `[β_S, β]`
with `Λ(β_S) = 0` and `N = N(β)`, there are couplings `β_N = β_S < β_{N-1} < ⋯ < β_0 = β` in
`[β_S, β]` with `Λ(β_k) - Λ(β_{k+1}) ≤ log 2` for every `k < N`. -/
theorem rungs_exist {Λ : ℝ → ℝ} {βS β : ℝ} (hβ : βS < β) (hc : ContinuousOn Λ (Icc βS β))
    (hm : MonotoneOn Λ (Icc βS β)) (h0 : Λ βS = 0) :
    ∃ b : ℕ → ℝ, b 0 = β ∧ b (rungCount (Λ β)) = βS ∧
      (∀ k ≤ rungCount (Λ β), b k ∈ Icc βS β) ∧
      (∀ k < rungCount (Λ β), b (k + 1) < b k) ∧
      (∀ k < rungCount (Λ β), Λ (b k) - Λ (b (k + 1)) ≤ Real.log 2) := by
  set N := rungCount (Λ β) with hNdef
  obtain ⟨hN1, hNup, hNlow⟩ := rungCount_spec (Λ β)
  rw [← hNdef] at hN1 hNup hNlow
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβS : βS ∈ Icc βS β := ⟨le_rfl, hβ.le⟩
  have hββ : β ∈ Icc βS β := ⟨hβ.le, le_rfl⟩
  have hΛβ : 0 ≤ Λ β := h0 ▸ hm hβS hββ hβ.le
  -- the target values `Λ β - k log 2` for `1 ≤ k < N` lie in `[Λ βS, Λ β]`
  have hivt : ∀ k : ℕ, 1 ≤ k → k < N → ∃ y ∈ Icc βS β, Λ y = Λ β - k * Real.log 2 := by
    intro k hk1 hkN
    have h2 : 2 ≤ N := by omega
    have hlow := hNlow h2
    have hkr : (k : ℝ) ≤ (N : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hkN
      linarith
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hmem : Λ β - k * Real.log 2 ∈ Icc (Λ βS) (Λ β) := by
      rw [h0]
      constructor <;> nlinarith
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc hβ.le hc hmem
    exact ⟨y, hy, hyv⟩
  classical
  let b : ℕ → ℝ := fun k =>
    if hk : k = 0 then β else if hkN : k < N then Classical.choose (hivt k (by omega) hkN) else βS
  have hb0 : b 0 = β := by simp [b]
  have hbN : b N = βS := by
    have : N ≠ 0 := by omega
    simp [b, this]
  have hbmid : ∀ k, 1 ≤ k → (hkN : k < N) →
      b k ∈ Icc βS β ∧ Λ (b k) = Λ β - k * Real.log 2 := by
    intro k hk1 hkN
    have hk0 : k ≠ 0 := by omega
    simp only [b, hk0, hkN, dif_neg, dif_pos, not_false_eq_true]
    exact Classical.choose_spec (hivt k hk1 hkN)
  -- values of `Λ` along the rungs
  have hval : ∀ k < N, Λ (b k) = Λ β - k * Real.log 2 := by
    intro k hkN
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [hb0]
    · exact (hbmid k hk hkN).2
  have hmemb : ∀ k ≤ N, b k ∈ Icc βS β := by
    intro k hkN
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; rw [hb0]; exact hββ
    · rcases lt_or_eq_of_le hkN with hlt | heq
      · exact (hbmid k hk hlt).1
      · subst heq; rw [hbN]; exact hβS
  refine ⟨b, hb0, hbN, hmemb, ?_, ?_⟩
  · intro k hkN
    have hstrict : ∀ y z, y ∈ Icc βS β → z ∈ Icc βS β → Λ y < Λ z → y < z := by
      intro y z hy hz hlt
      by_contra hge
      rw [not_lt] at hge
      exact absurd (hm hz hy hge) (not_le.2 hlt)
    rcases lt_or_eq_of_le (show k + 1 ≤ N by omega) with h | h
    · refine hstrict _ _ (hmemb _ h.le) (hmemb k hkN.le) ?_
      rw [hval k hkN, hval (k + 1) h]; push_cast; linarith
    · rw [h, hbN]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; rw [hb0]; exact hβ
      · refine hstrict _ _ hβS (hmemb k hkN.le) ?_
        have h2 : 2 ≤ N := by omega
        have := hNlow h2
        have hkN' : (k : ℝ) = N - 1 := by
          have : (k : ℝ) + 1 = N := by exact_mod_cast h
          linarith
        rw [hval k hkN, h0, hkN']; linarith
  · intro k hkN
    rw [hval k hkN]
    rcases lt_or_eq_of_le (show k + 1 ≤ N by omega) with h | h
    · rw [hval (k + 1) h]; push_cast; linarith
    · rw [h, hbN, h0]
      have hkN' : (k : ℝ) = N - 1 := by
        have : (k : ℝ) + 1 = N := by exact_mod_cast h
        linarith
      rw [hkN']; linarith

/-! ## The duration `d_N` -/

/-- The duration `d` pays for `N` rungs: `27^N u^{d/2}/64 ≤ 1/8192` with `u = 32/63`, written in
integers as `(27^N · 128)² · 32^d ≤ 63^d` (see `dReq_iff_rpow`). -/
def dReq (N d : ℕ) : Prop := (27 ^ N * 128) ^ 2 * 32 ^ d ≤ 63 ^ d

instance (N d : ℕ) : Decidable (dReq N d) := by unfold dReq; infer_instance

theorem dReq_succ {N d : ℕ} (h : dReq N d) : dReq N (d + 1) := by
  unfold dReq at *
  calc (27 ^ N * 128) ^ 2 * 32 ^ (d + 1) = ((27 ^ N * 128) ^ 2 * 32 ^ d) * 32 := by ring
    _ ≤ 63 ^ d * 63 := Nat.mul_le_mul h (by norm_num)
    _ = 63 ^ (d + 1) := by ring

theorem dReq_mono {N d d' : ℕ} (h : dReq N d) (hd : d ≤ d') : dReq N d' := by
  induction hd with
  | refl => exact h
  | step _ ih => exact dReq_succ ih

theorem dReq_anti {N N' d : ℕ} (h : dReq N' d) (hN : N ≤ N') : dReq N d := by
  unfold dReq at *
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hN)) 2)) h

theorem dReq_exists (N : ℕ) : ∃ d, dReq N d := by
  refine ⟨10 * N + 15, ?_⟩
  unfold dReq
  have h1 : 27 ^ 2 * 32 ^ 10 ≤ 63 ^ 10 := by norm_num
  have h2 : 128 ^ 2 * 32 ^ 15 ≤ 63 ^ 15 := by norm_num
  calc (27 ^ N * 128) ^ 2 * 32 ^ (10 * N + 15)
        = ((27 ^ 2) ^ N * (32 ^ 10) ^ N) * (128 ^ 2 * 32 ^ 15) := by
          rw [pow_right_comm 27 2 N, pow_add, pow_mul]; ring
    _ = (27 ^ 2 * 32 ^ 10) ^ N * (128 ^ 2 * 32 ^ 15) := by rw [mul_pow]
    _ ≤ (63 ^ 10) ^ N * 63 ^ 15 := Nat.mul_le_mul (Nat.pow_le_pow_left h1 N) h2
    _ = 63 ^ (10 * N + 15) := by rw [pow_add, pow_mul]

/-- The duration `d_N` of Bhattacharjee's closure theorem: the least `d` with
`27^N u^{d/2}/64 ≤ 1/8192`. -/
def dN (N : ℕ) : ℕ := Nat.find (dReq_exists N)

theorem dN_spec (N : ℕ) : dReq N (dN N) := Nat.find_spec (dReq_exists N)

theorem dReq_iff_dN_le (N d : ℕ) : dReq N d ↔ dN N ≤ d :=
  ⟨fun h => Nat.find_min' _ h, fun h => dReq_mono (dN_spec N) h⟩

/-- The integer form `dReq N d` is `27^N u^{d/2}/64 ≤ 1/8192`, `u = 32/63`. -/
theorem dReq_iff_rpow (N d : ℕ) :
    dReq N d ↔ (27 : ℝ) ^ N * (32 / 63 : ℝ) ^ ((d : ℝ) / 2) / 64 ≤ 1 / 8192 := by
  set s : ℝ := (32 / 63 : ℝ) ^ ((d : ℝ) / 2) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by norm_num) _
  have hs2 : s ^ 2 = (32 / 63 : ℝ) ^ d := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h63 : (0 : ℝ) < 63 ^ d := by positivity
  have key : dReq N d ↔ ((27 : ℝ) ^ N * s) ^ 2 ≤ (1 / 128) ^ 2 := by
    unfold dReq
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    have e : ((27 : ℝ) ^ N * s) ^ 2 = ((27 : ℝ) ^ N) ^ 2 * 32 ^ d / 63 ^ d := by
      rw [mul_pow, hs2, div_pow]; ring
    rw [e, div_le_iff₀ h63]
    constructor <;> intro h <;> nlinarith
  rw [key]
  have hx : 0 ≤ (27 : ℝ) ^ N * s := by positivity
  constructor
  · intro h
    have : (27 : ℝ) ^ N * s ≤ 1 / 128 := by
      by_contra hc
      rw [not_le] at hc
      have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
      nlinarith
    linarith
  · intro h
    have h1 : (27 : ℝ) ^ N * s ≤ 1 / 128 := by linarith
    exact pow_le_pow_left₀ hx h1 2

/-- The duration in real form: `dReq N d` iff `2 (N log 27 + log 128)/log(63/32) ≤ d`. -/
theorem dReq_iff_real (N d : ℕ) :
    dReq N d ↔ 2 * (N * Real.log 27 + Real.log 128) / Real.log (63 / 32) ≤ d := by
  have hpos : 0 < Real.log (63 / 32) := Real.log_pos (by norm_num)
  have hlog : Real.log (63 / 32) = Real.log 63 - Real.log 32 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [div_le_iff₀ hpos]
  unfold dReq
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  have e1 : Real.log (((27 : ℝ) ^ N * 128) ^ 2 * 32 ^ d) =
      2 * (N * Real.log 27 + Real.log 128) + d * Real.log 32 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have e2 : Real.log ((63 : ℝ) ^ d) = d * Real.log 63 := by rw [Real.log_pow]
  rw [e1, e2, hlog, mul_sub]
  constructor <;> intro h <;> linarith

/-- `d_N = ⌈2 (N log 27 + log 128)/log(63/32)⌉`. -/
theorem dN_eq_ceil (N : ℕ) :
    dN N = ⌈2 * (N * Real.log 27 + Real.log 128) / Real.log (63 / 32)⌉₊ := by
  apply le_antisymm
  · exact Nat.find_min' _ ((dReq_iff_real N _).2 (Nat.le_ceil _))
  · exact Nat.ceil_le.2 ((dReq_iff_real N _).1 (dN_spec N))

theorem dN_eq_of {N d : ℕ} (h1 : dReq N (d + 1)) (h2 : ¬ dReq N d) : dN N = d + 1 := by
  apply le_antisymm (Nat.find_min' _ h1)
  by_contra hc
  rw [not_le] at hc
  exact h2 (dReq_mono (dN_spec N) (Nat.lt_succ_iff.1 hc))

theorem dN_one : dN 1 = 25 := dN_eq_of (by unfold dReq; norm_num) (by unfold dReq; norm_num)
theorem dN_two : dN 2 = 34 := dN_eq_of (by unfold dReq; norm_num) (by unfold dReq; norm_num)
theorem dN_three : dN 3 = 44 := dN_eq_of (by unfold dReq; norm_num) (by unfold dReq; norm_num)
theorem dN_four : dN 4 = 54 := dN_eq_of (by unfold dReq; norm_num) (by unfold dReq; norm_num)
theorem dN_five : dN 5 = 63 := dN_eq_of (by unfold dReq; norm_num) (by unfold dReq; norm_num)
theorem dN_six : dN 6 = 73 := dN_eq_of (by unfold dReq; norm_num) (by unfold dReq; norm_num)
theorem dN_ten : dN 10 = 112 := dN_eq_of (by unfold dReq; norm_num) (by unfold dReq; norm_num)

theorem dN_pos (N : ℕ) : 0 < dN N := by
  by_contra h
  have h0 : dN N = 0 := by omega
  have := dN_spec N
  rw [h0] at this
  unfold dReq at this
  have : 1 ≤ 27 ^ N := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

/-- `N ↦ d_N` is nondecreasing, so `N ↦ 2^N d_N` is increasing. -/
theorem dN_mono {N N' : ℕ} (h : N ≤ N') : dN N ≤ dN N' :=
  Nat.find_min' _ (dReq_anti (dN_spec N') h)

theorem two_pow_mul_dN_strictMono : StrictMono (fun N => 2 ^ N * dN N) := by
  refine strictMono_nat_of_lt_succ (fun N => ?_)
  have h1 := dN_mono (Nat.le_succ N)
  have h2 := dN_pos N
  rw [pow_succ]
  nlinarith [Nat.one_le_two_pow (n := N)]

/-! ## Chaining the rungs: part (iii) -/

/-- Chaining: `a_k ≤ 27 a_{k+1}` for `k < N` gives `a_0 ≤ 27^N a_N`. -/
theorem chain_le (a : ℕ → ℝ) (N : ℕ) (h : ∀ k < N, a k ≤ 27 * a (k + 1)) :
    a 0 ≤ 27 ^ N * a N := by
  have : ∀ k ≤ N, a 0 ≤ 27 ^ k * a k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := h k (by omega)
      calc a 0 ≤ 27 ^ k * a k := h1
        _ ≤ 27 ^ k * (27 * a (k + 1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 27 ^ (k + 1) * a (k + 1) := by ring
  exact this N le_rfl

/-- The chaining inequality of part (iii) of **Bhattacharjee's closure theorem**: with
`T_k = 2^{N-k-1} d T_S`, the rung inequalities `X(2T_k; β_k) ≤ 27 X(T_k; β_{k+1})` (Lemma
`cl:lem:tradeoff`) and the strong end `X(d T_S; β_N) < u^{d/2}/64` (zero-one law at `β_S`), for a
duration `d` that pays for `N` rungs, give `X(2^N d T_S; β_0) < 1/8192`. -/
theorem closure_chain (X : ℕ → ℝ → ℝ) (β : ℕ → ℝ) (N d TS : ℕ)
    (hrung : ∀ k < N,
      X (2 * (2 ^ (N - k - 1) * d * TS)) (β k) ≤ 27 * X (2 ^ (N - k - 1) * d * TS) (β (k + 1)))
    (hbase : X (d * TS) (β N) < (32 / 63 : ℝ) ^ ((d : ℝ) / 2) / 64) (hd : dReq N d) :
    X (2 ^ N * d * TS) (β 0) < 1 / 8192 := by
  set a : ℕ → ℝ := fun k => X (2 ^ (N - k) * d * TS) (β k) with ha
  have hstep : ∀ k < N, a k ≤ 27 * a (k + 1) := by
    intro k hk
    have h1 : 2 * (2 ^ (N - k - 1) * d * TS) = 2 ^ (N - k) * d * TS := by
      obtain ⟨j, hj⟩ : ∃ j, N - k = j + 1 := ⟨N - k - 1, by omega⟩
      have hj' : N - k - 1 = j := by omega
      rw [hj', hj, pow_succ]; ring
    have h2 : N - (k + 1) = N - k - 1 := by omega
    have := hrung k hk
    rw [h1] at this
    simp only [ha, h2]
    exact this
  have hchain := chain_le a N hstep
  have haN : a N = X (d * TS) (β N) := by simp [ha]
  have ha0 : a 0 = X (2 ^ N * d * TS) (β 0) := by simp [ha]
  rw [← ha0]
  have h27 : (0 : ℝ) < 27 ^ N := by positivity
  calc a 0 ≤ 27 ^ N * a N := hchain
    _ < 27 ^ N * ((32 / 63 : ℝ) ^ ((d : ℝ) / 2) / 64) := by
        rw [haN]; exact mul_lt_mul_of_pos_left hbase h27
    _ = (27 : ℝ) ^ N * (32 / 63 : ℝ) ^ ((d : ℝ) / 2) / 64 := by ring
    _ ≤ 1 / 8192 := (dReq_iff_rpow N d).1 hd

/-- **Bhattacharjee's closure theorem, part (iii)**, in abstract form. Let `Λ` be continuous and
nondecreasing on `[β_S, β]` with `Λ(β_S) = 0` (for instance `Λ = ∫_{β_S} κ` with `κ ≥ 0`
integrable), `N = N(β)` the rung count and `d = d_N`. Assume the rung inequality
`X(2T; b') ≤ 27 X(T; b)` whenever `β_S ≤ b < b' ≤ β`, `Λ(b') - Λ(b) ≤ log 2` and `T ≥ T_S`
(what Lemma `cl:lem:tradeoff` gives under the level condition, by part (i)), and the strong end
`X(d T_S; β_S) < u^{d/2}/64` for `d ≥ 1`. Then `X(2^N d_N T_S; β) < 1/8192`, so the test scale
satisfies `T*(β) ≤ 2^{N(β)} d_{N(β)} T_S`. -/
theorem closure_iii {Λ : ℝ → ℝ} {βS β : ℝ} (hβ : βS < β) (hc : ContinuousOn Λ (Icc βS β))
    (hm : MonotoneOn Λ (Icc βS β)) (h0 : Λ βS = 0) (X : ℕ → ℝ → ℝ) (TS : ℕ)
    (hrung : ∀ b b' : ℝ, ∀ T : ℕ, βS ≤ b → b < b' → b' ≤ β → Λ b' - Λ b ≤ Real.log 2 →
      TS ≤ T → X (2 * T) b' ≤ 27 * X T b)
    (hbase : ∀ d : ℕ, 1 ≤ d → X (d * TS) βS < (32 / 63 : ℝ) ^ ((d : ℝ) / 2) / 64) :
    X (2 ^ rungCount (Λ β) * dN (rungCount (Λ β)) * TS) β < 1 / 8192 := by
  obtain ⟨b, hb0, hbN, hmem, hlt, hlog⟩ := rungs_exist hβ hc hm h0
  set N := rungCount (Λ β) with hN
  have h := closure_chain X b N (dN N) TS ?_ ?_ (dN_spec N)
  · rwa [hb0] at h
  · intro k hk
    refine hrung (b (k + 1)) (b k) _ (hmem (k + 1) hk).1 (hlt k hk) (hmem k hk.le).2 (hlog k hk) ?_
    have h1 : 1 ≤ 2 ^ (N - k - 1) := Nat.one_le_two_pow
    have h2 := dN_pos N
    calc TS = 1 * 1 * TS := by ring
      _ ≤ 2 ^ (N - k - 1) * dN N * TS := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
  · rw [hbN]; exact hbase _ (dN_pos N)

/-! ## Two constants -/

/-- Theorem `cl:thm:endterm` (b): `u^{13/2}/64 < 1/4160` with `u = 32/63`. -/
theorem clutch_threshold : (32 / 63 : ℝ) ^ ((13 : ℝ) / 2) / 64 < 1 / 4160 := by
  set s : ℝ := (32 / 63 : ℝ) ^ ((13 : ℝ) / 2) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg (by norm_num) _
  have hs2 : s ^ 2 = (32 / 63 : ℝ) ^ 13 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (13 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((13 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h13 : (32 / 63 : ℝ) ^ 13 < (1 / 65) ^ 2 := by norm_num
  have : s < 1 / 65 := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_le_mul hc hc (by norm_num) hs0
    nlinarith
  linarith

/-- The first arm of the table of conditional charts: `2^{N} d_N T_S = 2 · 25 · 645795 = 32289750`
for `N = 1`. -/
theorem first_arm : 2 ^ 1 * dN 1 * 645795 = 32289750 := by rw [dN_one]; norm_num

end YangMills.Bhattacharjee.Closure
