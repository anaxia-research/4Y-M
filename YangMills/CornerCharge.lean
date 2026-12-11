import Mathlib

/-!
# Bhattacharjee's corner charge and the checkerboard layer (Section `app:pil`)

Appendix S of the paper, Proposition `app:pil:prop:charge` and Remark `app:pil:rem:layer`. This module checks the
arithmetic:

* `subgraph_split`: the `2^17 - 1` nonempty closed subgraphs of `K_{2,2,2,2}` split into `13 745` with isolated seams
  and `117 326` crowded ones; the equality case `c = 28`, `e = 6` of `c(Γ) ≤ (14/3) e`.
* `charge_sum`: from `ch(a) ≤ (14/3) e(a)` at the sites with isolated seams, the excess at most `392` at the crowded
  ones and `Σ_a e(a) = 4 |γ|`, `f(γ) ≤ (56/3) |γ| + 392`.
* `corner_count`: `A_C ≤ (56/3) · 70.9 + 392 < 1716`, against `4 · 70.9 · 156 < 44243`; with `Φ₁² < 5.2531·10⁻⁶`,
  `(1/4)(2 · 1716 + 936) Φ₁² < 5.74·10⁻³`; the factors `44243/853 < 52`, `1716/853 < 2.02` and `5.74/3.47 < 1.66`.
* `layer`: the checkerboard layer has `4 + 16 = 20` positions per site, density `20 · 4/6 = 40/3`, and
  `(40/3) · 70.9 > 945 > 853`; for neck caps the density is `28/3` and `(28/3) · 70.9 < 662 ≤ 853`.

The values `c(Γ)` over all closed subgraphs and the counts of the layer are exhaustive computations of the paper.
-/

namespace YangMills.CornerCharge

/-- Proposition `app:pil:prop:charge`: `2^17 - 1 = 13745 + 117326`, and the equality case `28 = (14/3) · 6`. -/
theorem subgraph_split : 2 ^ 17 - 1 = 13745 + 117326 ∧ (28 : ℚ) = 14 / 3 * 6 := by
  norm_num

/-- Proposition `app:pil:prop:charge`: summing `ch(a) ≤ (14/3) e(a) + x(a)` over the sites, with total excess at most
`392` and `Σ_a e(a) = 4 |γ|`, gives `f(γ) ≤ (56/3) |γ| + 392`. -/
theorem charge_sum (f E X n : ℚ) (hf : f ≤ 14 / 3 * E + X) (hX : X ≤ 392) (hE : E = 4 * n) :
    f ≤ 56 / 3 * n + 392 := by
  subst hE; linarith

/-- The constants of Proposition `app:pil:prop:charge` and the comparison with the budget `3.47·10⁻³`. -/
theorem corner_count :
    (56 / 3 : ℚ) * (709 / 10) + 392 < 1716 ∧ 4 * (709 / 10 : ℚ) * 156 < 44243 ∧
    (229196 / 10 ^ 8 : ℚ) ^ 2 < 52531 / 10 ^ 10 ∧
    1 / 4 * (2 * 1716 + 936 : ℚ) * (52531 / 10 ^ 10) < 574 / 10 ^ 5 ∧
    (44243 : ℚ) / 853 < 52 ∧ (1716 : ℚ) / 853 < 202 / 100 ∧ (574 : ℚ) / 347 < 166 / 100 := by
  norm_num

/-- The bound on `A_C` from `f(γ) ≤ (56/3) |γ| + 392`, `n e^{-δn} < 70.9` and `e^{-δn} ≤ 1`, for every component. -/
theorem corner_weight (n w : ℚ) (hw1 : w ≤ 1) (hnw : n * w ≤ 709 / 10) :
    w * (56 / 3 * n + 392) ≤ 56 / 3 * (709 / 10) + 392 := by
  nlinarith

/-- Remark `app:pil:rem:layer`: `4 + 16 = 20` positions per site, four sites and six plaquettes per cube, density
`40/3`, and `(40/3) · 70.9 > 945 > 853`; for neck caps with one interior vertex the density is `28/3`. -/
theorem layer :
    4 + 16 = 20 ∧ (20 : ℚ) * 4 / 6 = 40 / 3 ∧ (40 / 3 : ℚ) * (709 / 10) > 945 ∧ (945 : ℚ) > 853 ∧
    (28 / 3 : ℚ) * (709 / 10) < 662 ∧ (662 : ℚ) ≤ 853 := by
  norm_num

end YangMills.CornerCharge
