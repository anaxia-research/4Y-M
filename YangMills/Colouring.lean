import Mathlib

/-!
# Bhattacharjee's colouring at three meeting points (Section `app:col:sec`)

Appendix S of the paper, Lemma `app:col:lem:trail`, Proposition `app:col:prop:count` and Proposition
`app:col:prop:three`. This module checks:

* `colour_count`: if the plaquettes whose plane contains the direction `d` number at least `4 w_d` for each of the
  four directions, then `|γ| ≥ 4 w_d` for every `d` and `|γ| ≥ 2 Σ_d w_d`: every plaquette has a plane with two
  directions, so summing over `d` counts it twice.
* `loop_factor`: `4^κ η^{1-κ} = η (4/η)^κ` with `η = 13/5`, and it increases with `κ` since `4/η = 20/13 > 1`; the
  cost `(4/η)² = 400/169 > 2.36` of the factorization at points that are apart.
* `spread_counts`: the number `c(s)` of `(a, b) ∈ Z²` with `max(0, a, b) - min(0, a, b) = s` is `6s` for
  `1 ≤ s ≤ 12`, and `o(s) = 2` integers have `|a| = s`.

The trail graph, the hub factorization and the position sums are proved in the paper.
-/

namespace YangMills.Colouring

/-- Proposition `app:col:prop:count`, with `n_{ij}` the number of plaquettes of colour `{i, j}`: from
`Σ_{j ≠ d} n_{dj} ≥ 4 w_d` for `d = 1, …, 4` follow `|γ| ≥ 4 w_d` and `|γ| ≥ 2 (w₁ + w₂ + w₃ + w₄)`. -/
theorem colour_count (n12 n13 n14 n23 n24 n34 w1 w2 w3 w4 : ℕ)
    (h1 : 4 * w1 ≤ n12 + n13 + n14) (h2 : 4 * w2 ≤ n12 + n23 + n24)
    (h3 : 4 * w3 ≤ n13 + n23 + n34) (h4 : 4 * w4 ≤ n14 + n24 + n34) :
    let g := n12 + n13 + n14 + n23 + n24 + n34
    4 * w1 ≤ g ∧ 4 * w2 ≤ g ∧ 4 * w3 ≤ g ∧ 4 * w4 ≤ g ∧ 2 * (w1 + w2 + w3 + w4) ≤ g := by
  intro g
  omega

/-- Lemma `app:col:lem:trail`: `4^κ η^{1-κ} = η (4/η)^κ` for `η = 13/5`. -/
theorem loop_identity (κ : ℕ) :
    (4 : ℚ) ^ κ * (13 / 5 : ℚ) ^ (1 - (κ : ℤ)) = 13 / 5 * (20 / 13) ^ κ := by
  rw [zpow_sub₀ (by norm_num : (13 / 5 : ℚ) ≠ 0), zpow_one, zpow_natCast, div_pow, div_pow]
  have h20 : (20 : ℚ) ^ κ = 4 ^ κ * 5 ^ κ := by rw [← mul_pow]; norm_num
  rw [h20]
  field_simp

/-- Lemma `app:col:lem:trail`: since `4/η = 20/13 > 1`, `η (4/η)^κ` increases with `κ`; and `(4/η)² = 400/169 > 2.36`. -/
theorem loop_factor (κ κ' : ℕ) (h : κ ≤ κ') :
    (13 / 5 : ℚ) * (20 / 13) ^ κ ≤ 13 / 5 * (20 / 13) ^ κ' ∧ ((20 : ℚ) / 13) ^ 2 = 400 / 169 ∧
    (400 : ℚ) / 169 > 236 / 100 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 20 / 13) h
  linarith

/-- The number of `(a, b)` in the box `[-s-1, s+1]²` with spread `max(0, a, b) - min(0, a, b) = s`; every pair of
spread `s` lies in the box. -/
def spreadCount (s : ℕ) : ℕ :=
  (((List.range (2 * s + 3)).flatMap fun i => (List.range (2 * s + 3)).map fun j =>
    ((i : ℤ) - s - 1, (j : ℤ) - s - 1)).filter
      (fun p => max (max 0 p.1) p.2 - min (min 0 p.1) p.2 == (s : ℤ))).length

/-- The number of integers `a` with `|a| = s`. -/
def absCount (s : ℕ) : ℕ := (((List.range (2 * s + 1)).map fun i => (i : ℤ) - s).filter (fun a => a.natAbs == s)).length

/-- Proposition `app:col:prop:three`: `c(0) = 1`, `c(s) = 6s` and `o(s) = 2` for `1 ≤ s ≤ 12`. -/
theorem spread_counts :
    spreadCount 0 = 1 ∧ (List.range 12).all (fun i => spreadCount (i + 1) == 6 * (i + 1)) = true ∧
    (List.range 12).all (fun i => absCount (i + 1) == 2) = true := by
  decide

end YangMills.Colouring
