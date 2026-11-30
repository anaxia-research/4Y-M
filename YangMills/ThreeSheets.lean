import Mathlib
import YangMills.SeamPay

/-!
# Three sheets on a link (Section `app:surg:sec:three`)

Bhattacharjee's cut and tree of pieces carried to links with six plaquettes and to plaquettes
with several sheets, as long as the seams stay apart. This module checks the exact arithmetic of
the section.

* `simple_total`, `simple_joins`, `fourtwo_total`, `fourtwo_apart`, `sixcycle_total`
  (Lemma `app:surg:lem:tables`) : the masses of a seam with three sheets.
* `six_charge`, `join_half` : `(5/3)(9/5) = 3`, and `(5/6)/(5/3) = 1/2`.
* `six_min` (Lemma `app:surg:lem:sixmin`) : `6 + 6 + 3 + 3 = 18`.
* `potV_le_one`, `step_E6`, `step_S6`, `step_D6`, `step_L6` (Theorem `app:surg:thm:six`) : the
  potential of the exploration with six plaquettes on a link.
* `cm_succ`, `shared_one`, `shared_two`, `shared_three` (Lemma `app:surg:lem:sharedlink`).
* `iso_fixed`, `ms_fixed` (Theorem `app:surg:thm:iso`, Proposition `app:surg:prop:sheets3`).
* `crowd_bottom`, `open_budget` (Proposition `app:surg:prop:crowdbottom`,
  Theorem `app:surg:thm:open`).
-/

namespace YangMills.ThreeSheets

open YangMills.SurfaceGrowth YangMills.Surgery YangMills.Gluing YangMills.FatWindow
  YangMills.SeamPay

/-! ### The masses of a seam -/

/-- Form (ii): `1`, `6`, `8` matchings with `3`, `2`, `1` cycles, `c(3) = 1/3`. -/
theorem simple_total : (1 : ℚ) / 3 * (1 + 6 / 4 + 8 / 16) = 1 := by norm_num

/-- Form (ii): nothing joined `1/3`, two given `R`-pairs `2 · (1/12)`, all three `8 · (1/48)`. -/
theorem simple_joins :
    (1 : ℚ) / 3 = 1 / 3 ∧ (2 : ℚ) * (1 / 3 * (1 / 4)) = 1 / 6 ∧ (8 : ℚ) * (1 / 3 * (1 / 16)) = 1 / 6 ∧
      (1 : ℚ) / 3 + 3 * (1 / 6) + 1 / 6 = 1 := by norm_num

/-- Form (iii): `(3,2)`, `(2,3)`, `(2,2)` once, `(2,1)`, `(1,2)`, `(1,1)` four times each. -/
theorem fourtwo_total :
    (1 : ℚ) / 3 * (1 + 1 + 1 / 2 + 4 * (1 / 4) + 4 * (1 / 4) + 4 * (1 / 8)) = 5 / 3 := by norm_num

/-- Form (iii): the common pair stays apart with mass `5/6`. -/
theorem fourtwo_apart : (1 : ℚ) / 3 * (1 + 1 + 1 / 2) = 5 / 6 := by norm_num

/-- Form (iv): `(3,1)`, `(1,3)` once, `(2,2)`, `(2,1)`, `(1,2)` three times, `(1,1)` four times. -/
theorem sixcycle_total :
    (1 : ℚ) / 3 * (1 + 1 + 3 * 1 + 3 * (1 / 2) + 3 * (1 / 2) + 4 * (1 / 4)) = 3 := by norm_num

/-- A six-plaquette seam passes `3 → 4` and `5 → 6`. -/
theorem six_charge : (5 : ℚ) / 3 * (9 / 5) = 3 := by norm_num

/-- One edge at a seam of form (iii), relative to the charged mass. -/
theorem join_half : (5 : ℚ) / 6 / (5 / 3) = 1 / 2 := by norm_num

/-- Lemma `app:surg:lem:sixmin`: far links, and transverse links at both ends. -/
theorem six_min : 6 + 6 + 3 + 3 = 18 := by norm_num

/-! ### The potential with six plaquettes on a link

A pending link is described by `i : Fin 6`: `i < 4` is type `3` with `i` live candidates,
`i = 4, 5` is type `5` with `i - 4`. A joined pending link is described by `j : Fin 4`:
`j < 3` is type `3` with `j` live candidates besides the joining one, `j = 3` is type `5`
with none. -/

def live (i : Fin 6) : ℕ := if i.val < 4 then i.val else i.val - 4
def five (i : Fin 6) : Bool := decide (4 ≤ i.val)
def phi (b : Bool) : ℚ := if b then 9 / 5 else 5 / 3
/-- `x ≤ d`: same type, at most as many live candidates. -/
def below (x d : Fin 6) : Bool := five x == five d && decide (live x ≤ live d)
/-- The rule steps at the link with fewer live candidates, type `5` first on ties. -/
def first (i j : Fin 6) : Bool :=
  decide (live i < live j) || (live i == live j && (five i || !five j))

def jLive (j : Fin 4) : ℕ := if j.val < 3 then j.val else 0
def jFive (j : Fin 4) : Bool := decide (j.val = 3)
/-- The descriptor of a joined link as a pending link (live candidates including the joining one). -/
def jFull (j : Fin 4) : Fin 6 := if j.val < 3 then ⟨j.val + 1, by omega⟩ else 5
/-- The joined descriptor with `p` live candidates besides the joining one, of the type of `d`. -/
def jOf (p : ℕ) (d : Fin 6) : Option (Fin 4) :=
  if five d then (if p = 0 then some 3 else none) else (if h : p < 3 then some ⟨p, by omega⟩ else none)

def VS (i : Fin 6) : ℚ := ![0, 1 / 3, 2 / 3, 1, 0, 9 / 25] i

/-- The potential on two pending links that are not joined, by the table of the section. -/
def VDo (i j : Fin 6) : ℚ :=
  match i.val, j.val with
  | 1, 1 => 1 / 5 | 1, 2 => 7 / 27 | 1, 3 => 1 / 3
  | 2, 2 => 14 / 27 | 2, 3 => 2 / 3 | 3, 3 => 1
  | 5, 1 => 27 / 125 | 5, 2 => 7 / 25 | 5, 3 => 9 / 25 | 5, 5 => 729 / 3125
  | _, _ => 0
def VD (i j : Fin 6) : ℚ := max (VDo i j) (VDo j i)

/-- The potential on two joined pending links. -/
def VLo (i j : Fin 4) : ℚ :=
  match i.val, j.val with
  | 0, 0 => 5 / 9 | 0, 1 => 5 / 9 | 0, 2 => 5 / 9
  | 1, 1 => 2 / 3 | 1, 2 => 7 / 9 | 2, 2 => 1
  | 3, 0 => 3 / 5 | 3, 1 => 3 / 5 | 3, 2 => 3 / 5 | 3, 3 => 81 / 125
  | _, _ => 0
def VL (i j : Fin 4) : ℚ := max (VLo i j) (VLo j i)

theorem potV_le_one :
    (∀ i, VS i ≤ 1) ∧ (∀ i j, VD i j ≤ 1) ∧ (∀ i j, VL i j ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold VS; decide +kernel
  · unfold VD VDo; decide +kernel
  · unfold VL VLo; decide +kernel

/-- Case (A): five steps of weight `1/5` to children with `V ≤ 1`. -/
theorem step_E6 : (5 : ℚ) * (1 / 5) * 1 ≤ 1 := by norm_num

/-- Case (B): `a` steps of weight `φ/5` to `E` or to one pending link. -/
theorem step_S6 : ∀ i j : Fin 6,
    ((live i : ℕ) : ℚ) * (1 / 5 * phi (five i)) * 1 ≤ VS i ∧
      ((live i : ℕ) : ℚ) * (1 / 5 * phi (five i)) * VS j ≤ VS i := by
  unfold live five phi VS; decide +kernel

/-- Case (C): `v` the link stepped at, `u` the other; `u` keeps at most its live candidates,
alone, with a new pending link, or joined to it with one candidate fewer. -/
theorem step_D6 : ∀ v u : Fin 6, first v u = true →
    (∀ x w : Fin 6, below x u = true →
      ((live v : ℕ) : ℚ) * (1 / 5 * phi (five v)) * max (VS x) (VD x w) ≤ VD v u) ∧
    (∀ p : ℕ, p < live u → ∀ w : Fin 4, ∀ j, jOf p u = some j →
      ((live v : ℕ) : ℚ) * (1 / 5 * phi (five v)) * VL j w ≤ VD v u) := by
  unfold first below live five phi jOf VS VD VDo VL VLo; decide +kernel

/-- Case (D): the joining step to `E`, and `p` other steps after which `u` keeps at most `q`. -/
theorem step_L6 : ∀ v u : Fin 4, first (jFull v) (jFull u) = true →
    ∀ x w : Fin 6, below x (jFull u) = true → live x ≤ jLive u →
      1 / 5 * phi (jFive v) * phi (jFive u) * 1 +
        ((jLive v : ℕ) : ℚ) * (1 / 5 * phi (jFive v)) * max (VS x) (VD x w) ≤ VL v u := by
  unfold first below live five phi jFull jLive jFive VS VD VDo VL VLo; decide +kernel

/-! ### A shared link -/

def cm (m : ℕ) : ℚ := 2 ^ m / ((m + 1).factorial : ℚ)

theorem cm_succ (m : ℕ) : cm (m + 1) = cm m * (2 / ((m : ℚ) + 2)) := by
  unfold cm
  rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Nat.factorial_succ (m + 1)]
  push_cast
  field_simp
  ring

theorem cm_pos (m : ℕ) : 0 < cm m := by unfold cm; positivity

/-- Lemma `app:surg:lem:sharedlink`, `b = 1`. -/
theorem shared_one (A : ℕ) (h : 1 ≤ A) : cm (A + 1) ≤ 2 / 3 * (cm A * cm 1) := by
  have hA : (1 : ℚ) ≤ A := by exact_mod_cast h
  have h1 : cm 1 = 1 := by unfold cm; norm_num [Nat.factorial]
  rw [cm_succ, h1]
  have hc := cm_pos A
  have : 2 / ((A : ℚ) + 2) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  nlinarith

/-- Lemma `app:surg:lem:sharedlink`, `b = 2`. -/
theorem shared_two (A : ℕ) (h : 2 ≤ A) : cm (A + 2) ≤ (2 / 3) ^ 2 * (cm A * cm 2) := by
  have hA : (2 : ℚ) ≤ A := by exact_mod_cast h
  have h2 : cm 2 = 2 / 3 := by unfold cm; norm_num [Nat.factorial]
  rw [show A + 2 = (A + 1) + 1 from rfl, cm_succ, cm_succ, h2]
  push_cast
  have hc := cm_pos A
  have : 2 / ((A : ℚ) + 2) * (2 / ((A : ℚ) + 1 + 2)) ≤ (2 / 3) ^ 2 * (2 / 3) := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; nlinarith
  nlinarith

/-- Lemma `app:surg:lem:sharedlink`, `b = 3`. -/
theorem shared_three (A : ℕ) (h : 3 ≤ A) : cm (A + 3) ≤ (2 / 3) ^ 3 * (cm A * cm 3) := by
  have hA : (3 : ℚ) ≤ A := by exact_mod_cast h
  have h3 : cm 3 = 1 / 3 := by unfold cm; norm_num [Nat.factorial]
  rw [show A + 3 = ((A + 1) + 1) + 1 from rfl, cm_succ, cm_succ, cm_succ, h3]
  push_cast
  have hc := cm_pos A
  have h0 : (0 : ℚ) ≤ (A : ℚ) - 3 := by linarith
  have hp : (210 : ℚ) ≤ ((A : ℚ) + 2) * ((A : ℚ) + 3) * ((A : ℚ) + 4) := by
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
  have hq : 0 < ((A : ℚ) + 2) * ((A : ℚ) + 3) * ((A : ℚ) + 4) := by positivity
  have key : cm A * (2 / ((A : ℚ) + 2)) * (2 / ((A : ℚ) + 3)) * (2 / ((A : ℚ) + 4))
      = cm A * (8 / (((A : ℚ) + 2) * ((A : ℚ) + 3) * ((A : ℚ) + 4))) := by
    rw [mul_assoc, mul_assoc, div_mul_div_comm, div_mul_div_comm]; norm_num [mul_assoc]
  have hle : 8 / (((A : ℚ) + 2) * ((A : ℚ) + 3) * ((A : ℚ) + 4)) ≤ 8 / 210 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  have : cm A * (8 / (((A : ℚ) + 2) * ((A : ℚ) + 3) * ((A : ℚ) + 4))) ≤ cm A * (8 / 210) :=
    mul_le_mul_of_nonneg_left hle hc.le
  have e1 : (A : ℚ) + 1 + 2 = (A : ℚ) + 3 := by ring
  have e3 : (A : ℚ) + 2 + 2 = (A : ℚ) + 4 := by ring
  rw [e1, e3, key]
  nlinarith

/-! ### The fixed points -/

def fI (Y : ℚ) : ℚ := 1 + Y / 2 + Y ^ 2 / 12
def xI (Y s : ℚ) : ℚ := tB * Psi ^ 2 * fI Y ^ 2 / (1 - s)
def cI (Y : ℚ) : ℚ := 1 / (Psi * fI Y)
def rhoI (Y s : ℚ) : ℚ := mu * xI Y s
/-- `G(Y,s)`, with the sizes `n ≥ 2024` bounded through `ϱ^2024 ≤ ϱ^244`. -/
def GI (Y s : ℚ) : ℚ :=
  exactG (xI Y s) + 12 * kappa * (rhoI Y s ^ 24 / (1 - rhoI Y s ^ 2) + rhoI Y s ^ 244 / (1 - rhoI Y s))
def f1 : ℚ := 1 + 1 / 200
def HI (Y s : ℚ) : ℚ :=
  bottom * max 1 ((fI Y / f1) ^ 48) / (1 - s) ^ 24 + 12 / 5 * cI Y * (5 * xI Y s) ^ 26
/-- `H³(f_Y,s)`, with `(5x)^2024 ≤ (5x)^244`. -/
def H3I (Y s : ℚ) : ℚ :=
  480 * cI Y ^ 2 / 5 ^ 6 * (5 * xI Y s) ^ 20 + 12 * cI Y ^ 2 / 5 * (5 * xI Y s) ^ 244

def Yi : ℚ := 66 / 10000

theorem iso_conds : 5 * xI Yi 0 ≤ 20 / 21 ∧ rhoI Yi 0 < 1 ∧
    5 * xI Yi (Yi / 4) ≤ 20 / 21 ∧ rhoI Yi (Yi / 4) < 1 := by
  unfold xI rhoI fI Yi; decide +kernel

/-- Theorem `app:surg:thm:iso` at `Y = 6.6·10⁻³`, `s = 0`. -/
theorem iso_fixed : GI Yi 0 + HI Yi 0 + H3I Yi 0 < 62726 / 10000000 := by decide +kernel

/-- Proposition `app:surg:prop:sheets3` at `Y = W = 6.6·10⁻³`. -/
theorem ms_fixed : GI Yi (Yi / 4) + HI Yi (Yi / 4) + H3I Yi (Yi / 4) < 65199 / 10000000 := by
  decide +kernel

theorem ms_le : (65199 : ℚ) / 10000000 ≤ Yi ∧ (62726 : ℚ) / 10000000 ≤ Yi := by
  norm_num [Yi]

theorem far_pow (z : ℚ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : z ^ 2024 ≤ z ^ 244 :=
  pow_le_pow_of_le_one h0 h1 (by norm_num)

/-! ### The smallest polymers in which seams meet, and the budget -/

/-- Proposition `app:surg:prop:crowdbottom`: the four sizes `16, 18, 20, 22`. -/
theorem crowd_bottom :
    (30647 / 10 ^ 13 + 67715 / 10 ^ 14 + 91105 / 10 ^ 15 + 29972 / 10 ^ 15 : ℚ) < 38631 / 10 ^ 13 := by
  norm_num

/-- Proposition `app:surg:prop:crowdbottom`: the supports with a given seam. -/
theorem crowd_counts : 120 + 1224 + 4818 + 65280 = 71442 := by norm_num

/-- Theorem `app:surg:thm:open`: the budget `α/2` with the allowance `8.48·10⁻³`. -/
theorem open_budget : (65199 : ℚ) / 10000000 + 38631 / 10 ^ 13 + 848 / 100000 < 3 / 200 := by
  norm_num

end YangMills.ThreeSheets
