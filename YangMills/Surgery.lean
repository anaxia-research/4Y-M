import Mathlib
import YangMills.SurfaceGrowth

/-!
# Bhattacharjee's surgery (Appendix `app:surg`)

The surgery, D. Bhattacharjee's invention, cuts a closed polymer at a link where it touches
itself; the seam factor `c(m) = 2^m/(m+1)!` of the Haar measure pays for the cut. This module
checks the exact arithmetic of the appendix.

* `c_one`, `c_two`, `c_three` : `c(1) = 1`, `c(2) = 2/3`, `c(3) = 1/3`.
* `fact_submul`, `c_submul` (Lemma `app:surg:lem:seam`(i)) : `c(a+b) ≤ (2/3) c(a) c(b)` for
  `a, b ≥ 1`.
* `seam_prod`, `push_one` (Lemma `app:surg:lem:seam`(ii),(iii)) : `4·6···(2m+2) = 2^m (m+1)!`,
  so `c(m) · 4·6···(2m+2) / 4^m = 1`: the push of a simple seam is exactly `1`.
* `nu_two`, `contact`, `self_contact`, `nonsimple` (Theorems `app:surg:thm:surgery`,
  `app:surg:thm:nonsimple`, Remark `app:surg:rem:lift`) : the law of a seam with `m = 2` is
  `2/3, 1/6, 1/6`; a contact is open with probability `1/3`; a seam inside one piece costs
  `1`; a non-simple seam costs `5/3`.
* `two_cubes`, `cube_chain` : `16 · 1/3 = 16/3` and `5/3 · 4 = 20/3`.
* `psi_value` (Proposition `app:surg:prop:tree`) : `(1 - (2/3)(3/200))⁻¹ = 100/99`.
* `t_le` : `t = a_{1/2} e^{α+d} ≤ 0.15315` from the enclosures of `YangMills.SurfaceGrowth`.
* `rho_le`, `emb_part`, `fixed_point`, `cluster_part` (Lemma `app:surg:lem:emb`, Proposition
  `app:surg:prop:cluster`) : the series `G` is below `1.297·10⁻³` at `0`, `G(7/5000) ≤ 7/5000`,
  and the clusters are below `1.9·10⁻⁵`.
* `cycle_half`, `u_lo`, `theta_two`, `theta_bounds` (Lemma `app:surg:lem:sheet`) : the cycle
  polynomial at `1/2`, `u ≥ 0.14784`, `θ_2 = b/(6u) < 0.677`, `θ_{k+1}/θ_k < 0.903`.
* `join_quarter`, `rhoS_le`, `sheet_fixed_point`, `sheet_part` (Theorem
  `app:surg:thm:monodromy`, Proposition `app:surg:prop:sheets`) : `1/4` per join of unfolded
  pieces, `G_3(9/20000)/3 ≤ 9/20000`, and the clusters of sheets below `1.5·10⁻⁶`.
* `strip_budget` (Theorem `app:surg:thm:strip`) :
  `1.297·10⁻³ + 1.9·10⁻⁵ + 1.5·10⁻⁶ + 0.0136 < 3/200`.
-/

namespace YangMills.Surgery

open YangMills.SurfaceGrowth

/-- The seam factor `c(m) = 2^m / (m+1)!`. -/
def c (m : ℕ) : ℚ := 2 ^ m / (m + 1).factorial

theorem c_one : c 1 = 1 := by norm_num [c, Nat.factorial]
theorem c_two : c 2 = 2 / 3 := by norm_num [c, Nat.factorial]
theorem c_three : c 3 = 1 / 3 := by norm_num [c, Nat.factorial]

/-- `3 (a+1)! (b+1)! ≤ 2 (a+b+1)!` for `a, b ≥ 1`. -/
theorem fact_submul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    3 * ((a + 1).factorial * (b + 1).factorial) ≤ 2 * (a + b + 1).factorial := by
  induction a, ha using Nat.le_induction with
  | base =>
    obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
    have h1 : (1 + (j + 1) + 1).factorial = (j + 3) * (j + 2).factorial := by
      rw [show 1 + (j + 1) + 1 = (j + 2) + 1 by ring, Nat.factorial_succ]
    rw [h1, show j + 1 + 1 = j + 2 by ring, show (1 : ℕ) + 1 = 2 from rfl, Nat.factorial_two]
    nlinarith [Nat.factorial_pos (j + 2)]
  | succ a ha ih =>
    have h1 : (a + 1 + 1).factorial = (a + 2) * (a + 1).factorial := by
      rw [Nat.factorial_succ]
    have h2 : (a + 1 + b + 1).factorial = (a + b + 2) * (a + b + 1).factorial := by
      rw [show a + 1 + b + 1 = (a + b + 1) + 1 by ring, Nat.factorial_succ]
    rw [h1, h2]
    have hab : a + 2 ≤ a + b + 2 := by omega
    calc 3 * ((a + 2) * (a + 1).factorial * (b + 1).factorial)
        = (a + 2) * (3 * ((a + 1).factorial * (b + 1).factorial)) := by ring
      _ ≤ (a + 2) * (2 * (a + b + 1).factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + b + 2) * (2 * (a + b + 1).factorial) := Nat.mul_le_mul_right _ hab
      _ = 2 * ((a + b + 2) * (a + b + 1).factorial) := by ring

/-- Lemma `app:surg:lem:seam`(i): the seam factor is submultiplicative with the factor `2/3`. -/
theorem c_submul (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    c (a + b) ≤ 2 / 3 * c a * c b := by
  have h := fact_submul a b ha hb
  have hA : (0 : ℚ) < (a + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB : (0 : ℚ) < (b + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hC : (0 : ℚ) < (a + b + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h' : (3 : ℚ) * ((a + 1).factorial * (b + 1).factorial) ≤ 2 * (a + b + 1).factorial := by
    exact_mod_cast h
  unfold c
  rw [pow_add]
  have e : 2 / 3 * (2 ^ a / ((a + 1).factorial : ℚ)) * (2 ^ b / ((b + 1).factorial : ℚ)) =
      2 ^ a * 2 ^ b * (2 / (3 * ((a + 1).factorial * (b + 1).factorial))) := by
    field_simp
  rw [e, div_eq_mul_one_div (2 ^ a * 2 ^ b : ℚ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ hC (by positivity)]
  linarith

/-- `4 · 6 ··· (2m+2) = 2^m (m+1)!`. -/
theorem seam_prod (m : ℕ) :
    (∏ k ∈ Finset.range m, ((4 : ℚ) + 2 * k)) = 2 ^ m * (m + 1).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hf : ((m + 1 + 1).factorial : ℚ) = (m + 2) * (m + 1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [Finset.prod_range_succ, ih, hf, pow_succ]
    ring

/-- Lemma `app:surg:lem:seam`(ii),(iii): `c(m) · 4·6···(2m+2) / 4^m = 1`, the push of a simple
seam is exactly one. -/
theorem push_one (m : ℕ) :
    c m * (∏ k ∈ Finset.range m, ((4 : ℚ) + 2 * k)) / 4 ^ m = 1 := by
  rw [seam_prod]
  have hF : ((m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h4 : (4 : ℚ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  unfold c
  rw [h4]
  field_simp

/-- The law of a seam with `m = 2`: `2/3` for the cut, `1/6` for each re-pairing. -/
theorem nu_two : c 2 * (4 : ℚ) ^ 2 / 4 ^ 2 = 2 / 3 ∧ c 2 * (4 : ℚ) ^ 1 / 4 ^ 2 = 1 / 6 ∧
    2 / 3 + 1 / 6 + 1 / 6 = (1 : ℚ) := by
  refine ⟨?_, ?_, by norm_num⟩ <;> norm_num [c, Nat.factorial]

/-- A contact between two pieces is open with probability `1/3`. -/
theorem contact : (1 : ℚ) - c 2 = 1 / 3 := by norm_num [c, Nat.factorial]

/-- A seam inside one piece costs exactly `1`: `c(2) (1 + 1/2) = 1`. -/
theorem self_contact : c 2 * (1 + 1 / 2) = 1 := by norm_num [c, Nat.factorial]

/-- A non-simple seam costs `5/3`: `c(2) (1 + 1 + 1/2) = 5/3`. -/
theorem nonsimple : c 2 * (1 + 1 + 1 / 2) = 5 / 3 := by norm_num [c, Nat.factorial]

/-- Two unit cubes on one link, and the chain of four cubes. -/
theorem two_cubes : (4 : ℚ) * 4 * (1 / 3) = 16 / 3 := by norm_num
theorem cube_chain : (5 : ℚ) / 3 * 4 = 20 / 3 := by norm_num

/-- Proposition `app:surg:prop:tree` at `F = α/2 = 3/200`. -/
theorem psi_value : (1 - (2 : ℚ) / 3 * (3 / 200))⁻¹ = 100 / 99 := by norm_num

/-- The activity of a sheet of spin `1/2`: `t = a_{1/2} e^{α+d} ≤ 0.15315`. -/
theorem t_le : (73923993645551 / 500000000000000 : ℚ) * Ehi ≤ 15315 / 100000 := by
  norm_num [Ehi]

def tB : ℚ := 15315 / 100000
def Psi : ℚ := 100 / 99

/-- `x(Y) = t Ψ² (1 + Y/3)²` and `ϱ(Y) = μ x(Y)`. -/
def xY (Y : ℚ) : ℚ := tB * Psi ^ 2 * (1 + Y / 3) ^ 2
def rho (Y : ℚ) : ℚ := mu * xY Y

/-- The exact part `Σ_{n ≤ 22} 12 N_p(n) x^n`. -/
def exactG (x : ℚ) : ℚ := (counts.map fun p => 12 * (p.2 : ℚ) * x ^ p.1).sum

/-- The tail of all sizes `n ≥ 2024`, with ratio at most `2/3`. -/
def far : ℚ := 3 * (2 / 3) ^ 2024

def G (Y : ℚ) : ℚ :=
  exactG (xY Y) + 12 * kappa * (rho Y ^ 24 / (1 - rho Y ^ 2) + far)

def Y0 : ℚ := 7 / 5000

theorem rho_le : rho 0 ≤ 2 / 3 ∧ rho Y0 ≤ 2 / 3 := by decide +kernel

/-- Lemma `app:surg:lem:emb`: the closed surfaces weigh below `1.297·10⁻³`. -/
theorem emb_part : G 0 < 1297 / 1000000 := by decide +kernel

/-- Proposition `app:surg:prop:cluster`: the fixed point `G(7/5000) ≤ 7/5000`. -/
theorem fixed_point : G Y0 ≤ Y0 := by decide +kernel

/-- Proposition `app:surg:prop:cluster`: the trees with at least one edge, the clusters,
weigh below `1.9·10⁻⁵`. -/
theorem cluster_part :
    exactG (xY Y0) - exactG (xY 0) +
      12 * kappa * (rho Y0 ^ 24 / (1 - rho Y0 ^ 2) - rho 0 ^ 24 / (1 - rho 0 ^ 2) + far)
      < 19 / 1000000 := by
  decide +kernel

/-- Lemma `app:surg:lem:sheet`: `Σ_{μ ∈ S_k} 2^{k - cyc μ} = 1·3···(2k-1)`, from the cycle
polynomial `x(x+1)···(x+k-1)` at `x = 1/2`. -/
theorem cycle_half (k : ℕ) :
    (∏ j ∈ Finset.range k, ((1 : ℚ) / 2 + j)) * 2 ^ k = ∏ j ∈ Finset.range k, (2 * (j : ℚ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, pow_succ, ← ih]
    ring

def bW : ℚ := 600203 / 1000000

/-- Partial sums of the series of `I_2(b)` (from below) and of `I_1(b)` (from above, with a
geometric tail), `b = 0.600203`. -/
def I2lo : ℚ := ((List.range 10).map fun k =>
  (bW / 2) ^ (2 * k + 2) / ((k.factorial : ℚ) * (k + 2).factorial)).sum
def I1hi : ℚ := ((List.range 10).map fun k =>
  (bW / 2) ^ (2 * k + 1) / ((k.factorial : ℚ) * (k + 1).factorial)).sum
  + (bW / 2) ^ 21 / ((Nat.factorial 10 : ℚ) * Nat.factorial 11) / (1 - (bW / 2) ^ 2 / (11 * 12))

/-- `u = a_{1/2}(b) = I_2(b)/I_1(b) ≥ 0.14784`. -/
theorem u_lo : (14784 : ℚ) / 100000 ≤ I2lo / I1hi := by decide +kernel

def uL : ℚ := 14784 / 100000

/-- `h(2) = 9b/(48u)` and `θ_2 = 2 h(2) (4/9) = b/(6u)`. -/
theorem theta_two (u : ℚ) (hu : u ≠ 0) : 2 * (9 * bW / (48 * u)) * (4 / 9) = bW / (6 * u) := by
  field_simp; ring

/-- Proposition `app:surg:prop:sheets`: `θ_2 < 0.677` and `θ_{k+1}/θ_k ≤ 2b/(9u) < 0.903`. -/
theorem theta_bounds : bW / (6 * uL) < 677 / 1000 ∧ 2 * bW / (9 * uL) < 903 / 1000 := by
  norm_num [bW, uL]

/-- A monodromy joining two unfolded pieces lowers `χ` by `2`: the factor `1/4`. -/
theorem join_quarter : (2 : ℚ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num

def xS (W : ℚ) : ℚ := tB * Psi ^ 2 / (1 - W / 4)

def G3 (W : ℚ) : ℚ :=
  exactG (xS W) + 12 * kappa * ((mu * xS W) ^ 24 / (1 - (mu * xS W) ^ 2) + far)

def W0 : ℚ := 9 / 20000

theorem rhoS_le : mu * xS W0 ≤ 2 / 3 := by decide +kernel

/-- Proposition `app:surg:prop:sheets`: the fixed point `G_3(W_0)/3 ≤ W_0`. -/
theorem sheet_fixed_point : G3 W0 / 3 ≤ W0 := by decide +kernel

/-- Proposition `app:surg:prop:sheets`: the clusters of sheets weigh below `1.5·10⁻⁶`. -/
theorem sheet_part :
    677 / 1000 * (exactG (xS W0) - exactG (xS 0) +
      12 * kappa * ((mu * xS W0) ^ 24 / (1 - (mu * xS W0) ^ 2)
        - (mu * xS 0) ^ 24 / (1 - (mu * xS 0) ^ 2) + far)) < 15 / 10000000 := by
  decide +kernel

/-- Theorem `app:surg:thm:strip`: the budget `α/2`. -/
theorem strip_budget :
    (1297 : ℚ) / 1000000 + 19 / 1000000 + 15 / 10000000 + 136 / 10000 < 3 / 200 := by
  norm_num

end YangMills.Surgery
