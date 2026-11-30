import Mathlib

/-!
# The quasi-heat flow (Appendix `app:qhf`)

The finite algebra of the quasi-heat flow of the Wilson weight `e^{b cos θ}` of `SU(2)`.
Spins are indexed by `k = 2j ∈ ℕ`, so the character of spin `j` is
`χ_k(θ) = sin((k+1)θ)/sin θ` and its dimension is `k + 1`.

* `char_step`, `clebsch_gordan`, `clebsch_gordan_wall`: `2 cos θ · χ_k = χ_{k-1} + χ_{k+1}`,
  with `χ_{-1} = 0` (the Clebsch–Gordan rule for the spin-`½` representation).
* `gen`: the generator `L` of the flow, `(L c)_0 = c_1/2`, `(L c)_{k+1} = (c_k + c_{k+2})/2`.
* `quasi_heat_flow`: if `I_0' = I_1` and `I_{n+1}' = (I_n + I_{n+2})/2`, then the
  coefficients `c_k = I_k - I_{k+2}` satisfy `c' = L c` (Theorem `app:qhf:thm:flow`).
* `leak_sum`, `leak`: `∑_k (L c)_k = ∑_k c_k - c_0/2` for finitely supported `c`: the flow
  loses mass only through the wall below spin `0`.
* `dim_sum`, `dim_conserved`: `∑_k (k+1) (L c)_k = ∑_k (k+1) c_k`: the flow keeps the
  value at the identity, `∑_j (2j+1) c_j(b) = e^b`.
* `mult`, `mult_succ_zero`, `mult_succ_succ`, `mult_eq_zero`, `tensor_dim`: multiplicities of
  the spins in the tensor powers of spin `½`, and `∑_k (k+1) m_n(k) = 2^n`.
* `riccati_root`, `riccati_pos`: below the positive root `B(b) = b/(3/2 + √(9/4 + b²))` the
  right side `1 - u² - 3u/b` of the Riccati equation of `a_{1/2} = I_2/I_1` is positive.
* `heat_damps`, `reverse_time`: the heat flow lowers every coefficient, and a quasi-heat step
  from `b` to `b + s` is a backward heat step of time `2/b - 2/(b+s) = 2s/(b(b+s)) > 0`.
-/

namespace YangMills.QuasiHeatFlow

open Finset

/-- Product to sum: `2 cos θ sin x = sin (x - θ) + sin (x + θ)`. -/
theorem char_step (θ x : ℝ) :
    2 * Real.cos θ * Real.sin x = Real.sin (x - θ) + Real.sin (x + θ) := by
  rw [Real.sin_sub, Real.sin_add]; ring

/-- The character of spin `k/2` of `SU(2)` at the eigen-angle `θ`. -/
noncomputable def chi (k : ℕ) (θ : ℝ) : ℝ := Real.sin ((k + 1) * θ) / Real.sin θ

/-- The Clebsch–Gordan rule `χ_½ χ_j = χ_{j-½} + χ_{j+½}` for `j ≥ ½`, with `χ_½ = 2 cos θ`. -/
theorem clebsch_gordan (k : ℕ) (θ : ℝ) :
    2 * Real.cos θ * chi (k + 1) θ = chi k θ + chi (k + 2) θ := by
  unfold chi
  push_cast
  have h := char_step θ (((k : ℝ) + 1 + 1) * θ)
  rw [show ((k : ℝ) + 1 + 1) * θ - θ = ((k : ℝ) + 1) * θ by ring,
    show ((k : ℝ) + 1 + 1) * θ + θ = ((k : ℝ) + 2 + 1) * θ by ring] at h
  rw [← add_div, ← h, mul_div_assoc]

/-- The wall: `χ_½ χ_0 = χ_½`. -/
theorem clebsch_gordan_wall (θ : ℝ) : 2 * Real.cos θ * chi 0 θ = chi 1 θ := by
  unfold chi
  push_cast
  rw [show ((1 : ℝ) + 1) * θ = 2 * θ by ring, Real.sin_two_mul, zero_add, one_mul,
    mul_div_assoc]
  ring

/-- The generator of the quasi-heat flow on spin coefficients (index `k = 2j`). -/
noncomputable def gen (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => c 1 / 2
  | k + 1 => (c k + c (k + 2)) / 2

/-- The spin coefficients `c_k = f_k - f_{k+2}` of a sequence `f` (for `f = I`, Bessel). -/
def coef (f : ℕ → ℝ → ℝ) (k : ℕ) (b : ℝ) : ℝ := f k b - f (k + 2) b

/-- The quasi-heat flow: the Bessel recurrences `I_0' = I_1`, `I_{n+1}' = (I_n + I_{n+2})/2`
give `c' = L c` for `c_k = I_k - I_{k+2}`. -/
theorem quasi_heat_flow (f : ℕ → ℝ → ℝ) (b : ℝ)
    (h0 : HasDerivAt (f 0) (f 1 b) b)
    (hs : ∀ n, HasDerivAt (f (n + 1)) ((f n b + f (n + 2) b) / 2) b) :
    ∀ k, HasDerivAt (coef f k) (gen (fun m => coef f m b) k) b := by
  intro k
  cases k with
  | zero =>
    refine (h0.sub (hs 1)).congr_deriv ?_
    show _ = coef f 1 b / 2
    simp only [coef]
    ring
  | succ m =>
    refine ((hs m).sub (hs (m + 2))).congr_deriv ?_
    show _ = (coef f m b + coef f (m + 2) b) / 2
    simp only [coef]
    ring

/-- The sum of `L c` over the first `N + 1` spins, with its boundary terms. -/
theorem leak_sum (c : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), gen c k =
      ∑ k ∈ range N, c k - c 0 / 2 + (c N + c (N + 1)) / 2 := by
  induction N with
  | zero => (simp [gen]; ring)
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [gen]
    ring

/-- Mass leaks only through the wall: `∑ (L c)_k = ∑ c_k - c_0/2` for finitely supported `c`. -/
theorem leak (c : ℕ → ℝ) (N : ℕ) (hc : ∀ k, N ≤ k → c k = 0) :
    ∑ k ∈ range (N + 1), gen c k = ∑ k ∈ range N, c k - c 0 / 2 := by
  rw [leak_sum, hc N le_rfl, hc (N + 1) (Nat.le_succ N)]
  ring

/-- The dimension-weighted sum of `L c`, with its boundary terms. -/
theorem dim_sum (c : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), ((k : ℝ) + 1) * gen c k =
      ∑ k ∈ range N, ((k : ℝ) + 1) * c k + (N : ℝ) / 2 * c N
        + ((N : ℝ) + 1) / 2 * c (N + 1) := by
  induction N with
  | zero => (simp [gen]; ring)
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [gen]
    push_cast
    ring

/-- The flow keeps the value at the identity: `∑ (k+1) (L c)_k = ∑ (k+1) c_k`. -/
theorem dim_conserved (c : ℕ → ℝ) (N : ℕ) (hc : ∀ k, N ≤ k → c k = 0) :
    ∑ k ∈ range (N + 1), ((k : ℝ) + 1) * gen c k = ∑ k ∈ range N, ((k : ℝ) + 1) * c k := by
  rw [dim_sum, hc N le_rfl, hc (N + 1) (Nat.le_succ N)]
  ring

/-- The multiplicity of spin `k/2` in the `n`-th tensor power of spin `½`. -/
def mult : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => mult n 1
  | n + 1, k + 1 => mult n k + mult n (k + 2)

theorem mult_succ_zero (n : ℕ) : mult (n + 1) 0 = mult n 1 := rfl

theorem mult_succ_succ (n k : ℕ) : mult (n + 1) (k + 1) = mult n k + mult n (k + 2) := rfl

/-- Spins above `n/2` do not occur in the `n`-th tensor power. -/
theorem mult_eq_zero : ∀ n k, n < k → mult n k = 0
  | 0, k, h => by simp [mult, Nat.pos_iff_ne_zero.mp h]
  | n + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [mult_succ_succ, mult_eq_zero n k (by omega), mult_eq_zero n (k + 2) (by omega)]

/-- The multiplicities obey the flow with the integer generator `2L`. -/
theorem mult_flow (n k : ℕ) :
    (mult (n + 1) k : ℝ) = 2 * gen (fun m => (mult n m : ℝ)) k := by
  cases k with
  | zero => (simp [mult, gen]; ring)
  | succ m => (simp [mult, gen]; ring)

/-- Dimension count of the tensor power: `∑_k (k+1) m_n(k) = 2^n`. -/
theorem tensor_dim (n : ℕ) :
    ∑ k ∈ range (n + 1), ((k : ℝ) + 1) * (mult n k : ℝ) = 2 ^ n := by
  induction n with
  | zero => simp [mult]
  | succ n ih =>
    have hc : ∀ k, n + 1 ≤ k → ((mult n k : ℕ) : ℝ) = 0 := by
      intro k hk; rw [mult_eq_zero n k (by omega)]; simp
    have key := dim_conserved (fun m => (mult n m : ℝ)) (n + 1) hc
    have hn : ∑ k ∈ range (n + 1 + 1), ((k : ℝ) + 1) * (mult (n + 1) k : ℝ) =
        2 * ∑ k ∈ range (n + 1 + 1), ((k : ℝ) + 1) * gen (fun m => (mult n m : ℝ)) k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; rw [mult_flow]; ring
    rw [hn, key, ih, pow_succ]; ring

/-- The positive root of `ρ² + (3/b) ρ - 1 = 0`. -/
theorem riccati_root (b : ℝ) (hb : 0 < b) :
    (b / (3 / 2 + Real.sqrt (9 / 4 + b ^ 2))) ^ 2
      + 3 / b * (b / (3 / 2 + Real.sqrt (9 / 4 + b ^ 2))) - 1 = 0 := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = Real.sqrt (9 / 4 + b ^ 2) := ⟨_, rfl⟩
  rw [← hSdef]
  have hS : S ^ 2 = 9 / 4 + b ^ 2 := by rw [hSdef]; exact Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := by rw [hSdef]; exact Real.sqrt_nonneg _
  have hpos : 3 / 2 + S ≠ 0 := by positivity
  have hb0 : b ≠ 0 := hb.ne'
  have key : (b / (3 / 2 + S)) ^ 2 + 3 / b * (b / (3 / 2 + S)) - 1
      = (b ^ 2 + 9 / 4 - S ^ 2) / (3 / 2 + S) ^ 2 := by
    field_simp
    ring
  rw [key, hS]
  ring

/-- Below the root, the Riccati right side `1 - u² - 3u/b` is positive, so `a_{1/2}' > 0`. -/
theorem riccati_pos (b u : ℝ) (hb : 0 < b) (hu : 0 < u)
    (hub : u < b / (3 / 2 + Real.sqrt (9 / 4 + b ^ 2))) :
    0 < 1 - u ^ 2 - 3 * u / b := by
  set B := b / (3 / 2 + Real.sqrt (9 / 4 + b ^ 2)) with hBdef
  have hroot := riccati_root b hb
  rw [← hBdef] at hroot
  have hfac : 1 - u ^ 2 - 3 * u / b = (B - u) * (B + u + 3 / b) := by
    have : 1 = B ^ 2 + 3 / b * B := by linarith
    rw [this]; ring
  rw [hfac]
  have h3 : 0 < 3 / b := by positivity
  apply mul_pos <;> linarith

/-- The heat flow lowers every spin coefficient: `e^{-t j(j+1)} ≤ 1` for `t ≥ 0`. -/
theorem heat_damps (t j : ℝ) (ht : 0 ≤ t) (hj : 0 ≤ j) : Real.exp (-(t * (j * (j + 1)))) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- A quasi-heat step from `b` to `b + s` is a backward heat step of time `2s/(b(b+s)) > 0`. -/
theorem reverse_time (b s : ℝ) (hb : 0 < b) (hs : 0 < s) :
    2 / b - 2 / (b + s) = 2 * s / (b * (b + s)) ∧ 0 < 2 * s / (b * (b + s)) := by
  refine ⟨?_, by positivity⟩
  field_simp
  ring

end YangMills.QuasiHeatFlow
