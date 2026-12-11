import Mathlib

/-!
# Bhattacharjee's bridge (Section `app:routes:sec:bridge`)

Appendix S of the paper, Definition `app:routes:def:neckcap`, Lemmas `app:routes:lem:neckcaps1` and
`app:routes:lem:neckcaps0`, Proposition `app:routes:prop:fatcaps` and the open sum `app:routes:eq:pos`.
This module checks the finite counts and the arithmetic:

* `subtree_counts`: the subtrees of `s` vertices through a vertex of the `4`-regular tree,
  `t_s (s + 1) = 2 C(3s, s - 1)`, are `1, 4, 18, 88` for `s ≤ 4`.
* `corner_graph_counts`: `K_{2,2,2,2}` has `24` edges and a cycle space of dimension `24 - 8 + 1 = 17`,
  so `2^17 - 1` nonempty even subgraphs.
* `charges`, `neck_density`: with `w = 5/6` a triangle carries `2 + 6w = 7` on three edges and a hexagon with
  twelve patterns `12 (2 - w) = 14` on six edges, both `7/3` per edge; with `Σ_y |Γ_y| = 4 |γ|` this gives the bound
  `(28/3) |γ|` of Lemma `app:routes:lem:neckcaps1`.
* `along_link`: `2 (1 + 5) + 6 = 18` caps per plaquette and `72` in a hyperplane at a link; `4 t_s` and
  `4 t_s / s` for the caps without interior vertex.
* `fat_caps`, `fat_caps_le`, `count_neck`: the three terms `2.3055·10⁻³`, `1.2264·10⁻⁴`, `4.6655·10⁻⁴` add up to less
  than `2.90·10⁻³`, for every `Φ ≤ 2.29196·10⁻³` and `y²/4 ≤ 0.0060871`; and `70.9 · 28/3 < 662 ≤ 853`.
* `far_prefactor`, `pos_max`: the far-hub factor `η/8` is `4/η = 20/13` times `η²/32`, and
  `(η/8) · 6.37·10⁻³ · Ψ⁻⁴ < 1.99·10⁻³`; `(2n - 2) y_s ≤ 2n - 4` for `n ≥ 26`.

The shapes of the neck caps, the charging argument and the enumeration of the `2^17 - 1` even subgraphs are proved
in the paper; the enumeration is a computer check there.
-/

namespace YangMills.Bridge

/-- Lemmas `app:routes:lem:neckcaps0` and `app:routes:lem:neckcapsall`: `t_s (s + 1) = 2 C(3s, s - 1)` gives
`t_1, …, t_4 = 1, 4, 18, 88`. -/
theorem subtree_counts :
    1 * (1 + 1) = 2 * Nat.choose 3 0 ∧ 4 * (2 + 1) = 2 * Nat.choose 6 1 ∧
    18 * (3 + 1) = 2 * Nat.choose 9 2 ∧ 88 * (4 + 1) = 2 * Nat.choose 12 3 := by
  decide

/-- The corner graph `K_{2,2,2,2}` on the eight links at a site: `C(8, 2) - 4 = 24` edges, a cycle space of
dimension `24 - 8 + 1 = 17`, and `2^17 - 1 = 131071` nonempty even subgraphs. -/
theorem corner_graph_counts :
    Nat.choose 8 2 - 4 = 24 ∧ 24 - 8 + 1 = 17 ∧ 2 ^ 17 - 1 = 131071 := by
  decide

/-- The charges of Lemma `app:routes:lem:neckcaps1` with `w = 5/6`: `7/3` per edge for a triangle and for a
hexagon with twelve patterns. -/
theorem charges :
    ((2 : ℚ) + 6 * (5 / 6)) / 3 = 7 / 3 ∧ (12 : ℚ) * (2 - 5 / 6) / 6 = 7 / 3 ∧ (4 : ℚ) * (7 / 3) = 28 / 3 := by
  norm_num

/-- Lemma `app:routes:lem:neckcaps1`: from `Σ_D 2κ(D) ≤ Σ_y N(Γ_y)`, `N(Γ) ≤ (7/3) |Γ|` and `Σ_y |Γ_y| = 4 |γ|`, the
sum is at most `(28/3) |γ|`. -/
theorem neck_density (S N E n : ℚ) (hS : S ≤ N) (hN : N ≤ 7 / 3 * E) (hE : E = 4 * n) :
    S ≤ 28 / 3 * n := by
  subst hE; linarith

/-- Lemma `app:routes:lem:neckcaps0`(ii): at most one cap of type (A) or (B) and five of type (C) at each of the two
corners of `p` off `λ`, and six with `p = q`: `2 (1 + 5) + 6 = 18`, so `72` for the four plaquettes of `H` at `λ`;
for the caps without interior vertex `m = 4 t_s = 72, 352` and `ρ = 4 t_s / s = 24, 88`. -/
theorem along_link :
    2 * (1 + 5) + 6 = 18 ∧ 4 * 18 = 72 ∧ 4 * 18 = 72 ∧ 4 * 88 = 352 ∧ 4 * 18 / 3 = 24 ∧ 4 * 88 / 4 = 88 := by
  decide

/-- The constants of Proposition `app:routes:prop:fatcaps`. -/
def Φ₁ : ℚ := 229196 / 10 ^ 8
def q : ℚ := 60871 / 10 ^ 7

/-- The three classes `C₁`, `C₀³`, `C₀⁴`: `(1/4)(2 · 70.9 · 28/3 + 6 · 72) Φ₁²`, `q (2 · 70.9 · 24 + 6 · 72) Φ₁²` and
`q (2 · 70.9 · 88 + 6 · 352) Φ₁²` with `q = 0.0060871 > y²/4`; their sum is below `2.90·10⁻³`. -/
theorem fat_caps :
    1 / 4 * (2 * (709 / 10) * (28 / 3) + 6 * 72) * Φ₁ ^ 2 < 23056 / 10 ^ 7 ∧
    q * (2 * (709 / 10) * 24 + 6 * 72) * Φ₁ ^ 2 < 12265 / 10 ^ 8 ∧
    q * (2 * (709 / 10) * 88 + 6 * 352) * Φ₁ ^ 2 < 46656 / 10 ^ 8 ∧
    1 / 4 * (2 * (709 / 10) * (28 / 3) + 6 * 72) * Φ₁ ^ 2 + q * (2 * (709 / 10) * 24 + 6 * 72) * Φ₁ ^ 2 +
      q * (2 * (709 / 10) * 88 + 6 * 352) * Φ₁ ^ 2 < 29 / 10 ^ 4 := by
  unfold Φ₁ q; norm_num

/-- Proposition `app:routes:prop:fatcaps` for every `0 ≤ Φ ≤ Φ₁` and `y²/4 ≤ q`. -/
theorem fat_caps_le (Φ c : ℚ) (hΦ0 : 0 ≤ Φ) (hΦ : Φ ≤ Φ₁) (hc : c ≤ q) :
    1 / 4 * (2 * (709 / 10) * (28 / 3) + 6 * 72) * Φ ^ 2 + c * (2 * (709 / 10) * 24 + 6 * 72) * Φ ^ 2 +
      c * (2 * (709 / 10) * 88 + 6 * 352) * Φ ^ 2 < 29 / 10 ^ 4 := by
  have h2 : Φ ^ 2 ≤ Φ₁ ^ 2 := pow_le_pow_left₀ hΦ0 hΦ 2
  have hp : 0 ≤ Φ ^ 2 := sq_nonneg Φ
  have e1 : c * Φ ^ 2 ≤ q * Φ₁ ^ 2 := mul_le_mul hc h2 hp (by unfold q; norm_num)
  have key := (fat_caps).2.2.2
  nlinarith [key, e1, h2, hp]

/-- `A_{C₁} ≤ 70.9 · 28/3 < 662 ≤ 853`, against `4 · 70.9 · 156 < 44243` before. -/
theorem count_neck : (709 / 10 : ℚ) * (28 / 3) < 662 ∧ (662 : ℚ) ≤ 853 ∧ 4 * (709 / 10 : ℚ) * 156 < 44243 := by
  norm_num

/-- The open sum `app:routes:eq:pos`: the far-hub factor `η/8` replaces `η²/32`, a factor `4/η = 20/13`, and with
`η = 13/5`, `Ψ = 100/99` and the hub sum `6.37·10⁻³`, `(η/8) · 6.37·10⁻³ · Ψ⁻⁴ < 1.99·10⁻³`. -/
theorem far_prefactor :
    ((13 / 5 : ℚ) / 8) / ((13 / 5) ^ 2 / 32) = 20 / 13 ∧
    (13 / 5 : ℚ) / 8 * (637 / 10 ^ 5) * (99 / 100) ^ 4 < 199 / 10 ^ 5 := by
  norm_num

/-- The maximum in `app:routes:eq:pos` is attained at `n = n(x₁)`: `(2n - 2) y_s ≤ 2n - 4` for `n ≥ 26` and
`y_s ≤ 0.780192`. -/
theorem pos_max (n y : ℚ) (hn : 26 ≤ n) (hy : y ≤ 780192 / 10 ^ 6) :
    (2 * n - 2) * y ≤ 2 * n - 4 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ 2 * n - 2) (by linarith : (0 : ℚ) ≤ 780192 / 10 ^ 6 - y)]

end YangMills.Bridge
