import Mathlib

/-!
# Bhattacharjee's cap ledger (Lemma `app:routes:lem:neckcapsall`, Proposition `app:routes:prop:ledger`)

Appendix S of the paper. The bound of the proof of Proposition `app:routes:prop:fatcaps` for a class `C` of caps
with `v` interior vertices is `B(C) = (1/4) y^{2-2v} (2 · 70.9 ρ + 6m) Φ₁²`, evaluated at
`y = t' Ψ² / (1 - s)`, `t' = 0.15236`, `Ψ = 100/99`, `s = 3/800` and `Φ₁ = 2.29196·10⁻³`. This module checks:

* `y_value`, `y_bounds`: `y = 1218880/7811397 < 0.15604` and `y²/4 < 0.0060871`.
* `subtrees`, `subtrees_lagrange`: `t_s = (2/(s+1)) C(3s, s-1) = (4/(s-1)) C(3s, s-2)` gives `t_5, …, t_8 =
  455, 2448, 13566, 76912`.
* `flat_densities`, `staircases`: the densities `4F(C_{s,v})` of Table `app:routes:tab:ledger` from the polyomino
  counts, and `2^{s-1} ≤ F(C_{s,0})` for `s = 5, …, 8`.
* `bumped_box`: the densities `8/8 = 1` and `24/8 = 3` of Bhattacharjee's bumped box.
* `ledger_lower`: every lower value of the table exceeds the room `3.47·10⁻³ - 2.90·10⁻³ = 5.7·10⁻⁴`, the closest
  being `C_{5,0}` at more than `1.75` times the room.
* `items_iv`: the bounds of item (iv): `2^{s+1}` staircases exceed the whole budget at `s = 9` (not at `s = 8`),
  `> 7.44·10⁻⁴` for `v = 1`, `> 3.0·10⁻²` for `v = 2` with a flat member, `> 1.3·10⁻²` for `v ≥ 3`, and for `v = 2`
  room only if `m ≤ 1` and `ρ < 0.033`.

The enumeration of the polyominoes and the construction of the boxes are computations of the paper.
-/

namespace YangMills.CapLedger

/-- `y = t' Ψ² / (1 - s)` at `t' = 0.15236`, `Ψ = 100/99`, `s = 3/800`. -/
def y : ℚ := 3809 / 25000 * (100 / 99) ^ 2 / (1 - 3 / 800)
def Φ₁ : ℚ := 229196 / 10 ^ 8
def room : ℚ := 347 / 10 ^ 5 - 290 / 10 ^ 5

theorem y_value : y = 1218880 / 7811397 := by unfold y; norm_num

/-- `y < 0.15604` and `y²/4 < 0.0060871`, the constants of Lemma `app:routes:lem:cap`. -/
theorem y_bounds : y < 15604 / 10 ^ 5 ∧ y ^ 2 / 4 < 60871 / 10 ^ 7 ∧ room = 57 / 10 ^ 5 := by
  unfold y room; norm_num

/-- Lemma `app:routes:lem:neckcapsall`: `t_s (s + 1) = 2 C(3s, s - 1)` for `s = 5, …, 8`. -/
theorem subtrees :
    455 * 6 = 2 * Nat.choose 15 4 ∧ 2448 * 7 = 2 * Nat.choose 18 5 ∧
    13566 * 8 = 2 * Nat.choose 21 6 ∧ 76912 * 9 = 2 * Nat.choose 24 7 := by
  decide

/-- The Lagrange form `t_s (s - 1) = 4 C(3s, s - 2)` agrees. -/
theorem subtrees_lagrange :
    455 * 4 = 4 * Nat.choose 15 3 ∧ 2448 * 5 = 4 * Nat.choose 18 4 ∧
    13566 * 6 = 4 * Nat.choose 21 5 ∧ 76912 * 7 = 4 * Nat.choose 24 6 := by
  decide

/-- Table `app:routes:tab:ledger`: `ρ ≥ 4F(C_{s,v})` from the polyomino counts
`F(C_{5,v}) = 55, 8`, `F(C_{6,v}) = 174, 40, 2`, `F(C_{7,v}) = 566, 168, 22`, `F(C_{8,v}) = 1868, 676, 134, 6`; the fixed
pentominoes number `55 + 8 = 63`. -/
theorem flat_densities :
    55 + 8 = 63 ∧ 4 * 55 = 220 ∧ 4 * 8 = 32 ∧ 4 * 174 = 696 ∧ 4 * 40 = 160 ∧ 4 * 2 = 8 ∧
    4 * 566 = 2264 ∧ 4 * 168 = 672 ∧ 4 * 22 = 88 ∧ 4 * 1868 = 7472 ∧ 4 * 676 = 2704 ∧ 4 * 134 = 536 ∧
    4 * 6 = 24 := by
  decide

/-- The `2^{s-1}` staircases of `s` cells are caps without interior vertex: `2^{s-1} ≤ F(C_{s,0})` for `s = 5, …, 8`. -/
theorem staircases : 2 ^ 4 ≤ 55 ∧ 2 ^ 5 ≤ 174 ∧ 2 ^ 6 ≤ 566 ∧ 2 ^ 7 ≤ 1868 := by decide

/-- Bhattacharjee's bumped box: each bump is worth eight plaquettes with the three flat cells beside it, and gives
four half-cubes with `2κ = 2` and twelve caps of `C_{5,2}` with `2κ = 2`: densities `8/8 = 1` and `24/8 = 3`. -/
theorem bumped_box : 3 + 5 = 8 ∧ (4 * 2 : ℚ) / 8 = 1 ∧ (12 * 2 : ℚ) / 8 = 3 := by norm_num

/-- `B` from below, with `m = 0`. -/
def Blow (v : ℕ) (ρ : ℚ) : ℚ := 1 / 4 * y ^ 2 / y ^ (2 * v) * (2 * (709 / 10) * ρ) * Φ₁ ^ 2

/-- Proposition `app:routes:prop:ledger`(iii): every lower value of Table `app:routes:tab:ledger` exceeds the room
`5.7·10⁻⁴`; the closest, `C_{5,0}`, by the factor `1.75`, and the others by at least `5.5`. -/
theorem ledger_lower :
    Blow 0 220 > 175 / 100 * room ∧ Blow 2 1 > 13 * room ∧ Blow 1 32 > 10 * room ∧ Blow 2 3 > 40 * room ∧
    Blow 0 696 > 55 / 10 * room ∧ Blow 1 160 > 52 * room ∧ Blow 2 8 > 107 * room ∧
    Blow 0 2264 > 18 * room ∧ Blow 1 672 > 219 * room ∧ Blow 2 88 > 1180 * room ∧
    Blow 0 7472 > 59 * room ∧ Blow 1 2704 > 883 * room ∧ Blow 2 536 > 7192 * room ∧
    Blow 3 24 > 13226 * room := by
  unfold Blow y Φ₁ room; norm_num

/-- Proposition `app:routes:prop:ledger`(iv): `(1/4) y² · 2 · 70.9 · 2^{s+1} Φ₁²` exceeds the whole budget
`3.47·10⁻³` at `s = 9` and not at `s = 8`; `(1/4) · 2 · 70.9 · 4 Φ₁² > 7.44·10⁻⁴ > room`;
`(1/4) y⁻² · 2 · 70.9 · 4 Φ₁² > 3.0·10⁻²`; `(1/4) y⁻⁴ · 6 Φ₁² > 1.3·10⁻²`; `(1/4) y⁻² · 6m Φ₁² > room` for `m = 2`; and
with `m = 1`, `ρ = 0.033` already gives `(1/4) y⁻² (2 · 70.9 · 0.033 + 6) Φ₁² > 5.7543·10⁻⁴`, the room
`3.47·10⁻³ - 2.89457·10⁻³` left by the unrounded sum of Proposition `app:routes:prop:fatcaps`. -/
theorem items_iv :
    1 / 4 * y ^ 2 * (2 * (709 / 10) * 2 ^ 10) * Φ₁ ^ 2 > 347 / 10 ^ 5 ∧
    1 / 4 * y ^ 2 * (2 * (709 / 10) * 2 ^ 9) * Φ₁ ^ 2 < 347 / 10 ^ 5 ∧
    1 / 4 * (2 * (709 / 10) * 4) * Φ₁ ^ 2 > 744 / 10 ^ 6 ∧ (744 / 10 ^ 6 : ℚ) > 57 / 10 ^ 5 ∧
    1 / 4 / y ^ 2 * (2 * (709 / 10) * 4) * Φ₁ ^ 2 > 3 / 10 ^ 2 ∧
    1 / 4 / y ^ 4 * 6 * Φ₁ ^ 2 > 13 / 10 ^ 3 ∧
    1 / 4 / y ^ 2 * (6 * 2) * Φ₁ ^ 2 > room ∧
    1 / 4 / y ^ 2 * (2 * (709 / 10) * (33 / 1000) + 6) * Φ₁ ^ 2 > 57543 / 10 ^ 8 ∧
    (57543 / 10 ^ 8 : ℚ) = 347 / 10 ^ 5 - 289457 / 10 ^ 8 := by
  unfold y Φ₁ room; norm_num

end YangMills.CapLedger
