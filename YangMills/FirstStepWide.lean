import Mathlib
import YangMills.OrbitBound
import YangMills.StarTower

/-!
# The first step of the tower up to `β = 0.3484` (Proposition `ly:prop:tower`(d))

For `n = 1` the orbit bound `(A)` with the constant `2·10⁻³` asks only that the single rise
`(Y₁ - Y₀)₊` be at most `2·10⁻³`, and `Y₁ = X(2024; β) < 1.99·10⁻³` suffices. The datum
bound `X(T; b) ≤ H(T)` with the contraction `λ'' = θ₂ λ` of Proposition `prop:combsource`
gives this for `1/3 < β ≤ 0.3484`.

* `wide_row`: at `B = 0.3484`, with `λ'' = t λ(B)`, `t = 1 - 2 g B² V`, `g = 3/40`,
  `V = (15 m)²/(5 (3 - 3 m + K A) + 16 B (1 - m))`, `K = 6B`, `m = 1/(3/2 + s')`,
  `A = K/(1 + s)`, `s' = 8147/2500 ≥ √(K² + 25/4)`, `s = 3656469/10⁶ ≤ √(K² + 9)`, and
  `r = 1010`, `q = (1 - 1/r)/λ''`: `q > 1`, `λ'' q < 1`, `q^r > 256` and
  `q^r > 768 B λ'' (1 + q) r 2024⁷ · 10⁵/199`, that is `H(2024) < 1.99·10⁻³`.
* `wide_scale`: `0.3484 · 3π²/11 < 0.94`, so the orbit of every `β ≤ 0.3484` has one step.
* `wide_step`: `log (1 + ∑_e h₁ e) < 1.99·10⁻³` gives `∑_e (h₁ e - h₀ e)₊ < 2·10⁻³`.
-/

namespace YangMills.FirstStepWide

open YangMills.OrbitBound

theorem wide_row :
    let B : ℝ := 3484 / 10000
    let s' : ℝ := 8147 / 2500
    let s : ℝ := 3656469 / 1000000
    let m : ℝ := 1 / (3 / 2 + s')
    let V : ℝ := (15 * m) ^ 2 / (5 * (3 - 3 * m + 6 * B * (6 * B / (1 + s))) + 16 * B * (1 - m))
    let t : ℝ := 1 - 2 * (3 / 40) * B ^ 2 * V
    let lam : ℝ := t * (3 * B * (4 + B) / (8 - 8 * B - 3 * B ^ 2))
    let q : ℝ := (1 - 1 / (1010 : ℝ)) / lam
    (6 * B) ^ 2 + 25 / 4 ≤ s' ^ 2 ∧ s ^ 2 ≤ (6 * B) ^ 2 + 9 ∧ 0 ≤ s ∧ 1 < q ∧ lam * q < 1 ∧
      (256 : ℝ) < q ^ 1010 ∧
      768 * B * lam * (1 + q) * 1010 * (2024 : ℝ) ^ 7 * (100000 / 199) < q ^ 1010 := by
  intro B s' s m V t lam q
  have hs' : (6 * B) ^ 2 + 25 / 4 ≤ s' ^ 2 := by simp only [s', B]; norm_num
  have hs : s ^ 2 ≤ (6 * B) ^ 2 + 9 := by simp only [s, B]; norm_num
  have hs0 : 0 ≤ s := by simp only [s]; norm_num
  have hq : q = 175854619846745154270312567818 / 163577764761868609987254889105 := by
    simp only [q, lam, t, V, m, s, s', B]; norm_num
  have hl : lam = 323916365865086356410405721 / 348572090875609820159192404 := by
    simp only [lam, t, V, m, s, s', B]; norm_num
  have ha : ((85174402648090947688332429886 : ℕ) : ℝ) ≤ (gridD : ℝ) * q := by
    rw [hq]; unfold gridD; norm_num
  have hq1 : 1 ≤ q := by rw [hq]; norm_num
  have hP : 768 * B * lam * (1 + q) * 1010 * (2024 : ℝ) ^ 7 * (100000 / 199) =
      ((631882318601850900699155486916549298137487353825092299653120 : ℕ) : ℝ) /
        ((17341461521061588552919822099 : ℕ) : ℝ) := by
    rw [hq, hl]; simp only [B]; norm_num
  clear_value q lam t V m s s' B
  have hN : gridD * 631882318601850900699155486916549298137487353825092299653120 <
      powLB 64 85174402648090947688332429886 gridD 1010 * 17341461521061588552919822099 := by
    decide +kernel
  have h256 : gridD * 256 < powLB 64 85174402648090947688332429886 gridD 1010 * 1 := by
    decide +kernel
  refine ⟨hs', hs, hs0, by rw [hq]; norm_num, by rw [hq, hl]; norm_num, ?_, ?_⟩
  · have := pow_gt_of_cert (Pn := 256) (Pd := 1) hq1 ha (by norm_num) h256
    simpa only [Nat.cast_one, div_one, Nat.cast_ofNat] using this
  · rw [hP]
    exact pow_gt_of_cert hq1 ha (by norm_num) hN

/-- The orbit of every `β ≤ 0.3484` has one step: `ℓ(β) ≤ 3π²β/11 < 0.94 < ℓ(1/3) + log 2`. -/
theorem wide_scale : (3484 / 10000 : ℝ) * (3 * Real.pi ^ 2 / 11) < 94 / 100 := by
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d4
  have h2 : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by gcongr
  nlinarith

/-- **The first step up to `0.3484`.** If `log (1 + ∑_e h₁ e) < 1.99 · 10⁻³` and all indices
are nonnegative, then `∑_e (h₁ e - h₀ e)₊ < 2 · 10⁻³`. -/
theorem wide_step {ι : Type*} (s : Finset ι) (h₀ h₁ : ι → ℝ)
    (h0 : ∀ e ∈ s, 0 ≤ h₀ e) (h1 : ∀ e ∈ s, 0 ≤ h₁ e)
    (hY : Real.log (1 + ∑ e ∈ s, h₁ e) < 199 / 100000) :
    ∑ e ∈ s, max (h₁ e - h₀ e) 0 < 2 / 10 ^ 3 := by
  have hsum : ∑ e ∈ s, max (h₁ e - h₀ e) 0 ≤ ∑ e ∈ s, h₁ e :=
    Finset.sum_le_sum fun e he => max_le (by linarith [h0 e he]) (h1 e he)
  have ha := YangMills.StarTower.le_of_log_le (∑ e ∈ s, h₁ e) (199 / 100000)
    (Finset.sum_nonneg h1) (by norm_num) hY.le
  have : (199 / 100000 : ℝ) / (1 - 199 / 100000) < 2 / 10 ^ 3 := by norm_num
  linarith

end YangMills.FirstStepWide
