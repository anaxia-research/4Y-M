import Mathlib
import YangMills.NearPairs

/-!
# Linked polymers at a smaller coupling (Section `app:surg:sec:smaller`)

The exploration with corner potentials bounds all linked supports at once:
`Z^lk(b) ≤ (13/2) S₀ r(b)^26` with `r = ρ x'(b)`, where `ρ` is the certified rate of the count and
`x'(b) = a_{1/2}(b) e^{α+d'} Ψ² / (1 - 3/800)`. This module checks the arithmetic of the theorem and
corollaries of that section.

* `size_mono`, `size_tail`, `size_sup` (Theorem `app:surg:thm:linkedrate`): for `0 ≤ r ≤ 99/100`
  and `27 r ≤ 26`, the weights `n/4 · rⁿ` (`26 ≤ n < 2024`) and `n rⁿ` (`n ≥ 2024`) are at most
  `(13/2) r^26`.
* `u_hi_a`, `x_hi_a`, `rate_a`, `linked_a` (Theorem `app:surg:thm:linkedrate`): at `b = 0.4484` and
  the rate `15/2`, `x' ≤ 0.11733`, `r ≤ 0.87995 ≤ 26/27` and `(13/2) S_Λ r^26 < 6.99·10⁻³`.
* `exp_seam`, `rate_seam` (Corollary `app:surg:cor:rate`): `e^{3/10} ≤ 1.34985881` and
  `5.1375 e^{3/10} ≤ 6.9349`, the rate of Bhattacharjee's seam-tracking count
  (Theorem `app:surg:thm:seamcount`, certificate of Proposition `app:surg:prop:seamcert`).
* `u_hi_b`, `x_hi_b`, `rate_b`, `linked_b` (Corollary `app:surg:cor:rate`): at `b = 0.4607` and the
  rate `6.9349`, `(13/2) S^W_Λ R_Z^26 < 6.99·10⁻³`.
* `room_a`, `room_b` : the room left for the unfolded pieces that use a plaquette twice.
* `x_hi_039`, `rate_039`, `linked_039`, `doubled_039` (Corollary `app:surg:cor:rest`): at `b = 0.39`
  the linked polymers, the pieces with one doubled plaquette (`≤ 2.408758·10⁻³`) and the isolated
  family (`≤ 1.9836105·10⁻³`) leave more than `2.4026·10⁻³` of the room `6.99·10⁻³`.
-/

namespace YangMills.ShorterStrip

open YangMills.Surgery YangMills.LongBaseBox YangMills.MeetingNodes

/-! ### The supremum over sizes -/

/-- `n rⁿ` decreases from `n = 26` on when `27 r ≤ 26`. -/
theorem size_mono (r : ℚ) (h0 : 0 ≤ r) (h1 : 27 * r ≤ 26) :
    ∀ n : ℕ, 26 ≤ n → (n : ℚ) * r ^ n ≤ 26 * r ^ 26 := by
  have h := YangMills.AllMeet.tail_mono_gen r 26 h0 (by push_cast; linarith)
  intro n hn
  have := h n hn
  push_cast at this
  linarith

theorem pow_99 : ((99 : ℚ) / 100) ^ 222 ≤ 11 / 100 := by norm_num

/-- `r^1998 ≤ 13/4048` for `0 ≤ r ≤ 99/100`. -/
theorem pow_1998 (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 99 / 100) : r ^ 1998 ≤ 13 / 4048 := by
  have hA : r ^ 222 ≤ 11 / 100 :=
    (pow_le_pow_left₀ h0 h1 222).trans pow_99
  have hB : r ^ 1998 = (r ^ 222) ^ 9 := by rw [← pow_mul]
  have hC : (r ^ 222) ^ 9 ≤ (11 / 100 : ℚ) ^ 9 :=
    pow_le_pow_left₀ (by positivity) hA 9
  rw [hB]
  exact hC.trans (by norm_num)

/-- The tail `n ≥ 2024`, weighted by `n`, is below `(13/2) r^26`. -/
theorem size_tail (r : ℚ) (h0 : 0 ≤ r) (h1 : 27 * r ≤ 26) (h2 : r ≤ 99 / 100) :
    ∀ n : ℕ, 2024 ≤ n → (n : ℚ) * r ^ n ≤ 13 / 2 * r ^ 26 := by
  intro n hn
  have hm : (n : ℚ) * r ^ n ≤ 2024 * r ^ 2024 := by
    have h := YangMills.AllMeet.tail_mono_gen r 2024 h0 (by
      push_cast
      nlinarith) n hn
    push_cast at h
    linarith
  have hs : r ^ 2024 = r ^ 26 * r ^ 1998 := by rw [← pow_add]
  have h26 : 0 ≤ r ^ 26 := by positivity
  have hp := pow_1998 r h0 h2
  have : 2024 * r ^ 2024 ≤ 13 / 2 * r ^ 26 := by
    rw [hs]
    nlinarith
  linarith

/-- Theorem `app:surg:thm:linkedrate`: every size weight `g(n) rⁿ` is at most `(13/2) r^26`, with
`g(n) = n/4` for `26 ≤ n < 2024` and `g(n) = n` for `n ≥ 2024`. -/
theorem size_sup (r : ℚ) (h0 : 0 ≤ r) (h1 : 27 * r ≤ 26) (h2 : r ≤ 99 / 100) (n : ℕ)
    (hn : 26 ≤ n) :
    (if n < 2024 then (n : ℚ) / 4 else n) * r ^ n ≤ 13 / 2 * r ^ 26 := by
  split_ifs with h
  · have := size_mono r h0 h1 n hn
    have e : (n : ℚ) / 4 * r ^ n = (n : ℚ) * r ^ n / 4 := by ring
    rw [e]
    linarith
  · exact size_tail r h0 h1 h2 n (by omega)

/-! ### The activity at a smaller coupling -/

/-- Upper partial sums of `I_2(b)` (with a geometric tail) and lower partial sums of `I_1(b)`. -/
def I2hi (b : ℚ) : ℚ := ((List.range 10).map fun k =>
  (b / 2) ^ (2 * k + 2) / ((k.factorial : ℚ) * (k + 2).factorial)).sum
  + (b / 2) ^ 22 / ((Nat.factorial 10 : ℚ) * Nat.factorial 12) / (1 - (b / 2) ^ 2 / (11 * 13))

def I1lo (b : ℚ) : ℚ := ((List.range 10).map fun k =>
  (b / 2) ^ (2 * k + 1) / ((k.factorial : ℚ) * (k + 1).factorial)).sum

/-- `x'(b) ≤ (I₂/I₁) e^{α+d'} Ψ² / (1 - s)`, with the enclosure above. -/
def xHi (b : ℚ) : ℚ := I2hi b / I1lo b * Ehi2 * Psi ^ 2 / (1 - sN)

def S0a : ℚ := 297949 / 10 ^ 7

def bA : ℚ := 4484 / 10000

theorem u_hi_a : I2hi bA / I1lo bA ≤ 11117252 / 10 ^ 8 := by decide +kernel

theorem x_hi_a : xHi bA ≤ 11732537 / 10 ^ 8 := by decide +kernel

/-- At `b = 0.4484` the rate `15/2` gives `r ≤ 0.87995 ≤ 26/27`. -/
theorem rate_a : 15 / 2 * xHi bA ≤ 87995 / 100000 ∧ 27 * (87995 / 100000 : ℚ) ≤ 26 := by
  constructor
  · have := x_hi_a; linarith
  · norm_num

/-- Theorem `app:surg:thm:linkedrate`: `(13/2) S_Λ r^26 < 6.99·10⁻³` at `b = 0.4484`. -/
theorem linked_a : 13 / 2 * S0a * (87995 / 100000 : ℚ) ^ 26 < 699 / 10 ^ 5 := by
  norm_num [S0a]

/-! ### Bhattacharjee's seam-tracking count -/

def E3 : ℚ := 134985881 / 10 ^ 8

/-- `e^{3/10} ≤ 1.34985881`, from the Taylor bound of order `10`. -/
theorem exp_seam : Real.exp (3 / 10) ≤ (E3 : ℝ) := by
  have hx : |(3 / 10 : ℝ)| ≤ 1 := by norm_num [abs_of_nonneg]
  have h := Real.exp_bound hx (n := 10) (by norm_num)
  have h' := (abs_sub_le_iff.mp h).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h'
  norm_num [abs_of_nonneg] at h'
  norm_num [E3]
  linarith

/-- The effective rate `μ e^C` of the certificate `μ = 5.1375`, `C = 3/10` is at most `6.9349`. -/
theorem rate_seam : (51375 / 10000 : ℚ) * E3 ≤ 69349 / 10000 := by norm_num [E3]

def S0b : ℚ := 114505273 / 10 ^ 9

def bB : ℚ := 4607 / 10000

theorem u_hi_b : I2hi bB / I1lo bB ≤ 11416978 / 10 ^ 8 := by decide +kernel

theorem x_hi_b : xHi bB ≤ 12048851 / 10 ^ 8 := by decide +kernel

theorem rate_b : 69349 / 10000 * xHi bB ≤ 83558 / 100000 ∧ 27 * (83558 / 100000 : ℚ) ≤ 26 := by
  constructor
  · have := x_hi_b; linarith
  · norm_num

/-- Corollary `app:surg:cor:rate`: `(13/2) S^W_Λ R_Z^26 < 6.99·10⁻³` at `b = 0.4607`. -/
theorem linked_b : 13 / 2 * S0b * (83558 / 100000 : ℚ) ^ 26 < 699 / 10 ^ 5 := by
  norm_num [S0b]

/-! ### The room left for the doubled pieces -/

/-- The room `6.99·10⁻³ - (13/2) S₀ r^26` is positive at both couplings. -/
theorem room_a : 0 < 699 / 10 ^ 5 - 13 / 2 * S0a * (87995 / 100000 : ℚ) ^ 26 := by
  have := linked_a; linarith

theorem room_b : 0 < 699 / 10 ^ 5 - 13 / 2 * S0b * (83558 / 100000 : ℚ) ^ 26 := by
  have := linked_b; linarith

/-! ### The coupling `0.39` (Corollary `app:surg:cor:rest`) -/

def b39 : ℚ := 39 / 100

theorem x_hi_039 : xHi b39 ≤ 1022502 / 10 ^ 7 := by decide +kernel

theorem rate_039 : 15 / 2 * xHi b39 ≤ 766877 / 10 ^ 6 := by
  have := x_hi_039; linarith

/-- The linked polymers at `0.39`: `(13/2) S_Λ r^26 ≤ 1.9496·10⁻⁴`. -/
theorem linked_039 : 13 / 2 * S0a * (766877 / 10 ^ 6 : ℚ) ^ 26 ≤ 19496 / 10 ^ 8 := by
  norm_num [S0a]

/-- With the bound on the linked polymers at `0.39`, the bound `2.408758·10⁻³` on the pieces with one
doubled plaquette (Theorem `app:surg:thm:onedoubled`) and the bound `1.9836105·10⁻³` on the isolated
family (Theorem `app:surg:thm:isofam`), more than `2.4026·10⁻³` of the room is left. -/
theorem doubled_039 (Z D1 Di : ℚ) (hZ : Z ≤ 13 / 2 * S0a * (766877 / 10 ^ 6 : ℚ) ^ 26)
    (h1 : D1 ≤ 2408758 / 10 ^ 9) (hi : Di ≤ 19836105 / 10 ^ 10) :
    Z + D1 + Di + 24026 / 10 ^ 7 < 699 / 10 ^ 5 := by
  have := linked_039
  linarith

end YangMills.ShorterStrip
