import Mathlib

/-!
# Stars, Hadamard indices and the Pontryagin tower (Definition `ly:def:stars`)

The finite algebra of Propositions `ly:prop:stars` and `ly:prop:tower`.

* `chi`: the characters `χ_e(z) = (-1)^{e·z}` of the twist group `ℤ₂³`;
  `hadamard_orthogonal`: `∑_z χ_e(z) χ_{e'}(z) = 8 δ_{e e'}`, that is `H Hᵀ = 8 I` for the
  Sylvester–Hadamard matrix `H = (χ_e(z))`; `chi_symm`, `chi_zero`.
* `reverse_construction`, `twisted_of_branches`: the Hadamard indices of the branches are
  recovered from those of the twisted cycles, and conversely (Proposition `ly:prop:stars`(c)).
* `index_le_sum`, `index_shift`: `r₁^ℓ ≤ h(ℓ) ≤ r₁^{ℓ-m} h(m)` (Proposition `ly:prop:stars`(a)).
* `derangements_two`, `derangements_three`, `derangements_four`, `derangements_four_pairs`,
  `shuffle_coefficients`: the shuffle formula of Proposition `ly:prop:stars`(b) for
  `n ≤ 4`: the permutations without fixed points and their cycle types give the Taylor
  coefficients `a₂/2`, `a₃/3`, `a₄/4 + a₂²/8` of `exp (∑_{ℓ≥2} a_ℓ w^ℓ/ℓ)`.
* `log_step`, `posPart_sum_le`, `tower_step`, `tower_closes`: the steps of the tower bound the
  rises of the orbit (Proposition `ly:prop:tower`(b),(c)).
* `base_rung`: `log (1 + a) ≤ 3.36·10⁻⁵` gives `a < 3.37·10⁻⁵` (Proposition `ly:prop:tower`(a)).
* `first_step_scale`, `first_step`: the first step of the tower for `β ≤ 0.34658`
  (Proposition `ly:prop:tower`(d)): the orbit has one step, and `X(2024; β) < 10⁻⁷` gives
  `∑_e (h_{1,e} - h_{0,e})_+ < 1.0001·10⁻⁷`.
-/

namespace YangMills.StarTower

open Finset

/-- The twist group `ℤ₂³` and its Pontryagin dual, both written as `Fin 3 → ZMod 2`. -/
abbrev Cube := Fin 3 → ZMod 2

/-- The character `χ_e(z) = (-1)^{e·z}`. -/
def chi (e z : Cube) : ℤ := if (∑ k, e k * z k) = 0 then 1 else -1

/-- Orthogonality of the characters: `H Hᵀ = 8 I` for the Sylvester–Hadamard matrix. -/
theorem hadamard_orthogonal :
    ∀ e e' : Cube, (∑ z : Cube, chi e z * chi e' z) = if e = e' then 8 else 0 := by
  decide +kernel

/-- The characters are symmetric in the branch and the twist. -/
theorem chi_symm : ∀ e z : Cube, chi e z = chi z e := by
  decide +kernel

/-- The trivial character. -/
theorem chi_zero : ∀ z : Cube, chi 0 z = 1 := by
  decide +kernel

/-- Each character takes the values `±1`. -/
theorem chi_sq : ∀ e z : Cube, chi e z * chi e z = 1 := by
  decide +kernel

/-- **Reverse construction.** If the twisted indices are `t z = ∑_e χ_e(z) a e`, then
`a e = (1/8) ∑_z χ_e(z) t z`. -/
theorem reverse_construction (a : Cube → ℝ) (e : Cube) :
    (1 / 8 : ℝ) * ∑ z : Cube, (chi e z : ℝ) * ∑ e' : Cube, (chi e' z : ℝ) * a e' = a e := by
  have h : ∀ e' : Cube, (∑ z : Cube, (chi e z : ℝ) * (chi e' z : ℝ)) =
      if e = e' then 8 else 0 := by
    intro e'
    have := hadamard_orthogonal e e'
    have hc : ((∑ z : Cube, chi e z * chi e' z : ℤ) : ℝ) =
        ∑ z : Cube, (chi e z : ℝ) * (chi e' z : ℝ) := by push_cast; rfl
    rw [← hc, this]; split_ifs <;> simp
  calc (1 / 8 : ℝ) * ∑ z : Cube, (chi e z : ℝ) * ∑ e' : Cube, (chi e' z : ℝ) * a e'
      = (1 / 8 : ℝ) * ∑ e' : Cube, (∑ z : Cube, (chi e z : ℝ) * (chi e' z : ℝ)) * a e' := by
        congr 1
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun z _ => by ring
    _ = (1 / 8 : ℝ) * ∑ e' : Cube, (if e = e' then (8 : ℝ) else 0) * a e' := by
        simp_rw [h]
    _ = a e := by
        simp [Finset.sum_ite_eq]

/-- The twisted indices from the branches: `h^{(z)} = ∑_e χ_e(z) h_e`, with
`∑_e χ_e(z) δ_{e,0} = 1` for the removed vacuum. -/
theorem twisted_of_branches (z : Cube) :
    (∑ e : Cube, (chi e z : ℝ) * (if e = 0 then 1 else 0)) = 1 := by
  rw [Finset.sum_eq_single (0 : Cube)]
  · simp [chi_zero z]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- One eigenvalue is at most the Hadamard index: `r j ^ ℓ ≤ ∑ r^ℓ`. -/
theorem index_le_sum {ι : Type*} (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i)
    (j : ι) (hj : j ∈ s) (ℓ : ℕ) : r j ^ ℓ ≤ ∑ i ∈ s, r i ^ ℓ :=
  Finset.single_le_sum (f := fun i => r i ^ ℓ) (fun i hi => pow_nonneg (hr i hi) ℓ) hj

/-- Shift of the cycle length: if all `r i ≤ ρ`, then `∑ r^ℓ ≤ ρ^{ℓ-m} ∑ r^m` for `m ≤ ℓ`. -/
theorem index_shift {ι : Type*} (s : Finset ι) (r : ι → ℝ) (ρ : ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hρ : ∀ i ∈ s, r i ≤ ρ) (m ℓ : ℕ) (hm : m ≤ ℓ) :
    ∑ i ∈ s, r i ^ ℓ ≤ ρ ^ (ℓ - m) * ∑ i ∈ s, r i ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 : r i ^ ℓ = r i ^ (ℓ - m) * r i ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [h1]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hr i hi) (hρ i hi) _)
    (pow_nonneg (hr i hi) m)

/-- The single permutation of two slices without fixed points. -/
theorem derangements_two :
    (univ.filter (fun σ : Equiv.Perm (Fin 2) => ∀ i, σ i ≠ i)).card = 1 := by
  decide +kernel

/-- The two `3`-cycles. -/
theorem derangements_three :
    (univ.filter (fun σ : Equiv.Perm (Fin 3) => ∀ i, σ i ≠ i)).card = 2 := by
  decide +kernel

/-- Nine permutations of four slices without fixed points. -/
theorem derangements_four :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) => ∀ i, σ i ≠ i)).card = 9 := by
  decide +kernel

/-- Three of them are products of two transpositions; the other six are `4`-cycles. -/
theorem derangements_four_pairs :
    (univ.filter (fun σ : Equiv.Perm (Fin 4) => (∀ i, σ i ≠ i) ∧ σ * σ = 1)).card = 3 := by
  decide +kernel

/-- The shuffle formula for `n ≤ 4`: with one `2`-cycle, two `3`-cycles, and six `4`-cycles
and three pairs of transpositions, `(1/n!) ∑_{σ ∈ D_n} ∏_c a_{|c|}` equals the Taylor
coefficient of `exp (a₂ w²/2 + a₃ w³/3 + a₄ w⁴/4 + …)`. -/
theorem shuffle_coefficients (a₂ a₃ a₄ : ℝ) :
    (1 / 2 : ℝ) * (1 * a₂) = a₂ / 2 ∧
    (1 / 6 : ℝ) * (2 * a₃) = a₃ / 3 ∧
    (1 / 24 : ℝ) * (6 * a₄ + 3 * a₂ ^ 2) = a₄ / 4 + (a₂ / 2) ^ 2 / 2 := by
  refine ⟨by ring, by ring, by ring⟩

/-- `x ↦ log (1 + x)` is increasing and `1`-Lipschitz on `[0, ∞)`. -/
theorem log_step (a a' : ℝ) (ha : 0 ≤ a) (ha' : 0 ≤ a') :
    max (Real.log (1 + a') - Real.log (1 + a)) 0 ≤ max (a' - a) 0 := by
  rcases le_total a a' with h | h
  · apply max_le_max _ le_rfl
    have hpos : 0 < 1 + a := by linarith
    rw [← Real.log_div (by linarith) hpos.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (1 + a') / (1 + a) by positivity)
    have h2 : (1 + a') / (1 + a) - 1 = (a' - a) / (1 + a) := by field_simp; ring
    have h3 : (a' - a) / (1 + a) ≤ a' - a := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  · have h1 : Real.log (1 + a') ≤ Real.log (1 + a) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]

/-- The positive part of a sum is at most the sum of the positive parts. -/
theorem posPart_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    max (∑ i ∈ s, x i) 0 ≤ ∑ i ∈ s, max (x i) 0 := by
  apply max_le
  · exact Finset.sum_le_sum fun i _ => le_max_left _ _
  · exact Finset.sum_nonneg fun i _ => le_max_right _ _

/-- **One step of the tower.** With `Y = log (1 + ∑_e h_e)`, the rise of `Y` is at most the
sum over the branches of the rises of the Hadamard indices. -/
theorem tower_step {ι : Type*} (s : Finset ι) (h h' : ι → ℝ)
    (hh : ∀ e ∈ s, 0 ≤ h e) (hh' : ∀ e ∈ s, 0 ≤ h' e) :
    max (Real.log (1 + ∑ e ∈ s, h' e) - Real.log (1 + ∑ e ∈ s, h e)) 0 ≤
      ∑ e ∈ s, max (h' e - h e) 0 := by
  calc _ ≤ max ((∑ e ∈ s, h' e) - ∑ e ∈ s, h e) 0 :=
        log_step _ _ (Finset.sum_nonneg hh) (Finset.sum_nonneg hh')
    _ = max (∑ e ∈ s, (h' e - h e)) 0 := by rw [Finset.sum_sub_distrib]
    _ ≤ _ := posPart_sum_le _ _

/-- **The tower closes the orbit.** If the steps of all branches sum to at most `c`, the
total rise of `Y i = log (1 + ∑_e h i e)` along the orbit is at most `c`. -/
theorem tower_closes {ι : Type*} (s : Finset ι) (h : ℕ → ι → ℝ)
    (hh : ∀ i, ∀ e ∈ s, 0 ≤ h i e) (n : ℕ) (c : ℝ)
    (hc : ∑ i ∈ range n, ∑ e ∈ s, max (h (i + 1) e - h i e) 0 ≤ c) :
    ∑ i ∈ range n, max (Real.log (1 + ∑ e ∈ s, h (i + 1) e) -
      Real.log (1 + ∑ e ∈ s, h i e)) 0 ≤ c :=
  le_trans (Finset.sum_le_sum fun i _ => tower_step s (h i) (h (i + 1)) (hh i) (hh (i + 1))) hc

/-- **The base rung.** `log (1 + a) ≤ 3.36·10⁻⁵` with `a ≥ 0` gives `a < 3.37·10⁻⁵`. -/
theorem base_rung (a : ℝ) (ha : 0 ≤ a) (hY : Real.log (1 + a) ≤ 336 / 10 ^ 7) :
    a < 337 / 10 ^ 7 := by
  have h1 : 1 + a ≤ Real.exp (336 / 10 ^ 7) := by
    have := Real.exp_le_exp.mpr hY
    rwa [Real.exp_log (by linarith)] at this
  set y : ℝ := 336 / 10 ^ 7 with hy
  have hy1 : y < 1 := by norm_num [hy]
  have hk : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have hb : 1 - y ≤ Real.exp (-y) := by have := Real.add_one_le_exp (-y); linarith
  have h2 : Real.exp y * (1 - y) ≤ 1 := by nlinarith [Real.exp_pos y]
  have h3 : (1 + a) * (1 - y) ≤ 1 := by
    have : 0 ≤ 1 - y := by linarith
    nlinarith
  have h4 : a * (1 - y) ≤ y := by nlinarith
  have h5 : a ≤ y / (1 - y) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h6 : y / (1 - y) < 337 / 10 ^ 7 := by
    rw [hy, div_lt_iff₀ (by norm_num)]; norm_num
  linarith

/-- `log (1 + a) ≤ y` with `a ≥ 0` and `y < 1` gives `a ≤ y / (1 - y)`. -/
theorem le_of_log_le (a y : ℝ) (ha : 0 ≤ a) (hy1 : y < 1) (hY : Real.log (1 + a) ≤ y) :
    a ≤ y / (1 - y) := by
  have h1 : 1 + a ≤ Real.exp y := by
    have := Real.exp_le_exp.mpr hY
    rwa [Real.exp_log (by linarith)] at this
  have hk : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have hb : 1 - y ≤ Real.exp (-y) := by have := Real.add_one_le_exp (-y); linarith
  have h2 : Real.exp y * (1 - y) ≤ 1 := by nlinarith [Real.exp_pos y]
  have h3 : (1 + a) * (1 - y) ≤ 1 := by
    have : 0 ≤ 1 - y := by linarith
    nlinarith
  rw [le_div_iff₀ (by linarith)]; nlinarith

/-- The scale function at the ends of the first strip: `ℓ(1/3) ≥ (1/3)(3π²/11 - γ₂/4) > 0.86`,
`3π²/11 · 0.34658 < 0.94`, and `0.94 < 0.86 + log 2`, so the orbit of `β ≤ 0.34658` has one
step. -/
theorem first_step_scale :
    (86 / 100 : ℝ) < (1 / 3) * (3 * Real.pi ^ 2 / 11 - (51 / 121) / 4) ∧
    (34658 / 100000 : ℝ) * (3 * Real.pi ^ 2 / 11) < 94 / 100 ∧
    (94 / 100 : ℝ) < 86 / 100 + Real.log 2 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have hl := Real.log_two_gt_d9
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · linarith

/-- **The first step of the tower.** If `log (1 + ∑_e h₁ e) < 10⁻⁷` and all indices are
nonnegative, then `∑_e (h₁ e - h₀ e)_+ < 1.0001 · 10⁻⁷`. -/
theorem first_step {ι : Type*} (s : Finset ι) (h₀ h₁ : ι → ℝ)
    (h0 : ∀ e ∈ s, 0 ≤ h₀ e) (h1 : ∀ e ∈ s, 0 ≤ h₁ e)
    (hY : Real.log (1 + ∑ e ∈ s, h₁ e) < 1 / 10 ^ 7) :
    ∑ e ∈ s, max (h₁ e - h₀ e) 0 < 10001 / 10 ^ 11 := by
  have hsum : ∑ e ∈ s, max (h₁ e - h₀ e) 0 ≤ ∑ e ∈ s, h₁ e :=
    Finset.sum_le_sum fun e he => max_le (by linarith [h0 e he]) (h1 e he)
  have ha := le_of_log_le (∑ e ∈ s, h₁ e) (1 / 10 ^ 7) (Finset.sum_nonneg h1)
    (by norm_num) hY.le
  have : (1 / 10 ^ 7 : ℝ) / (1 - 1 / 10 ^ 7) < 10001 / 10 ^ 11 := by norm_num
  linarith

end YangMills.StarTower
