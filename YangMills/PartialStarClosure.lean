import Mathlib
import YangMills.DenseSites

/-!
# Closure at a partial star (Theorem `ly:thm:closure`, Corollary `ly:cor:closure`)

The closure theorem at a partial star and the minimal sizes that follow from it are due to
J. M. Lockwood. A closed polymer with `m` star plaquettes at a site and at most `m + 3`
plaquettes outside the star consists there of complete cube triples, one for each triangle of
signed unit vectors on three axes. With `r_e` the number of chosen triangles through the pair `e`,
the polymer is closed when `r_e ≥ 1` on the present pairs and `r_e ≠ 1` on the missing ones.

This module checks:

* `cost_bound` : the capacity count `2a + b ≥ 2m`, `a + b + c = q ≤ m + 3` gives `b + 2c ≤ 6`.
* `cut_sizes`, `enumerator` : the cuts of the graph on the eight signed vectors and the weight
  enumerator of its cycle space (`1, 32, 102, 288, 992, …`).
* `cover` : a search for at most `f` triangles closing a star `S` (bitmask over the `24` pairs),
  branching at the first open pair and pruned by `3f`; the representatives of the classes of
  stars under the symmetries of the axes, with no cover of the stated size (`m23`, `m20_even`,
  `m18_nopart`) and with covers (`closed` witnesses) attaining the minimal sizes (`m22_attained`,
  `m20_attained`, `m20_odd_attained`, `m19_attained`, `m18_attained`).

The search over the plaquettes of capacity one and zero near the star, which gives the closure
theorem itself, and the counts of stars and polymers in each class, are exhaustive computations
in exact arithmetic outside Lean.
-/

namespace YangMills.PartialStarClosure

open YangMills.DenseSites

/-- The capacity count of the closure theorem. -/
theorem cost_bound (a b c m q : ℕ) (h1 : 2 * m ≤ 2 * a + b) (h2 : a + b + c = q)
    (h3 : q ≤ m + 3) : b + 2 * c ≤ 6 := by omega

/-! ### The weight enumerator of the cycle space -/

/-- The size of the cut between a set `X ⊆ {0,…,6}` (bitmask) and its complement. -/
def cutSize (X : ℕ) : ℕ :=
  (pairs.filter fun p => X.testBit p.1 != X.testBit p.2).length

/-- The cuts, with the vertex `7` outside: sizes `0, 6, 10, 12, 14, 16` in `1, 8, 24, 44, 48, 3`
ways. -/
theorem cut_sizes :
    [0, 6, 10, 12, 14, 16].map (fun d => ((List.range 128).filter fun X => cutSize X = d).length)
      = [1, 8, 24, 44, 48, 3] ∧
    ((List.range 128).all fun X => cutSize X ∈ [0, 6, 10, 12, 14, 16]) := by
  decide +kernel

/-- `[x^k] (1+x)^{24-d} (1-x)^d`. -/
def coefK (d k : ℕ) : ℤ :=
  ((List.range (k + 1)).map fun i =>
    ((Nat.choose (24 - d) (k - i) * Nat.choose d i : ℕ) : ℤ) * (-1) ^ i).sum

/-- The MacWilliams sum `(1/128) Σ_d C_d (1+x)^{24-d}(1-x)^d`, coefficient by coefficient. -/
def enumCoef (k : ℕ) : ℤ :=
  ([(0, 1), (6, 8), (10, 24), (12, 44), (14, 48), (16, 3)].map fun p =>
    (p.2 : ℤ) * coefK p.1 k).sum / 128

theorem enumerator :
    (List.range 25).map enumCoef =
      [1, 0, 0, 32, 102, 288, 992, 2688, 5727, 10368, 15648, 19392, 20596, 19392, 15648, 10368,
        5727, 2688, 992, 288, 102, 32, 0, 0, 1] := by
  decide +kernel

/-! ### Covers of a partial star by cube triples -/

def full : ℕ := 2 ^ 24 - 1

/-- The number of pairs in a mask. -/
def pop (n : ℕ) : ℕ := ((List.range 24).filter fun i => n.testBit i).length

/-- The open pairs: present pairs of `S` not yet in a triangle (`c1`), and missing pairs in
exactly one (`c1` without `c2`). -/
def openPairs (S c1 c2 : ℕ) : ℕ :=
  (S &&& (full ^^^ c1)) ||| ((c1 &&& (full ^^^ c2)) &&& (full ^^^ S))

/-- `cover f S c1 c2 used` is `true` if at most `f` further triangles, not in `used`, close `S`. -/
def cover : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, S, c1, c2, _ => openPairs S c1 c2 == 0
  | f + 1, S, c1, c2, used =>
    if openPairs S c1 c2 = 0 then true
    else if 3 * (f + 1) < pop (S &&& (full ^^^ c1)) then false
    else
      (triangles.filter fun t => t &&& lowBit (openPairs S c1 c2) != 0 && !used.contains t).any
        fun t => cover f S (c1 ||| t) (c2 ||| (c1 &&& t)) (t :: used)

/-- The degree of the signed vector `v` in the star `S`. -/
def degree (S v : ℕ) : ℕ :=
  ((List.range 24).filter fun i => S.testBit i &&
    ((pairs.getD i (0, 0)).1 == v || (pairs.getD i (0, 0)).2 == v)).length

/-- `T` is a set of distinct triangles whose cube triples close the star `S`: every present pair
in a triangle, no missing pair in exactly one, and no vector of degree one. -/
def closed (S : ℕ) (T : List ℕ) : Bool :=
  T.Nodup && T.all (fun t => triangles.contains t) &&
  (let c := T.foldl (fun (acc : ℕ × ℕ) t => (acc.1 ||| t, acc.2 ||| (acc.1 &&& t))) (0, 0)
   openPairs S c.1 c.2 == 0) &&
  (List.range 8).all fun v => degree S v != 1

/-- `m = 23`: no cover by eight triangles, so `q ≥ 27` and `|γ| ≥ 50` (the representative misses
the pair `23`; the `24` stars form one class). -/
theorem m23 : pop 8388607 = 23 ∧ cover 8 8388607 0 0 [] = false := by decide +kernel

/-- `m = 22` with two odd vertices (two classes, `24 + 96` stars): covers by eight triangles,
`|γ| = 46`. -/
theorem m22_attained :
    pop 4194303 = 22 ∧ pop 7864319 = 22 ∧
    closed 4194303 [8201, 262162, 2097188, 34880, 131712, 1049856, 1069056, 2686976] = true ∧
    closed 7864319 [8201, 131082, 262162, 2097188, 34880, 65920, 4195840, 1069056] = true := by
  decide +kernel

/-- `m = 20` with even degrees (three classes, `6 + 48 + 48` stars): no cover by seven
triangles, so `|γ| ≥ 44`. -/
theorem m20_even :
    pop 1048575 = 20 ∧ pop 3407871 = 20 ∧ pop 7863679 = 20 ∧
    cover 7 1048575 0 0 [] = false ∧ cover 7 3407871 0 0 [] = false ∧
    cover 7 7863679 0 0 [] = false := by
  decide +kernel

/-- `m = 20` with even degrees: covers by eight triangles, `|γ| = 44`. -/
theorem m20_attained :
    closed 1048575 [4101, 8201, 16401, 524322, 34880, 65920, 131712, 263296] = true ∧
    closed 3407871 [4101, 8201, 16401, 65542, 2097188, 34880, 131712, 1049856] = true ∧
    closed 7863679 [4101, 8201, 16401, 65542, 2097188, 34880, 1049856, 4587520] = true := by
  decide +kernel

/-- `m = 20` with two odd vertices: covers by seven triangles, `|γ| = 41`, in the three classes
(`192 + 192 + 384` stars) where they exist. -/
theorem m20_odd_attained :
    pop 3604479 = 20 ∧ pop 3668991 = 20 ∧ pop 7798271 = 20 ∧
    closed 3604479 [8201, 262162, 2097188, 34880, 131712, 1049856, 1069056] = true ∧
    closed 3668991 [8201, 262162, 2097188, 34880, 65920, 131712, 1069056] = true ∧
    closed 7798271 [32801, 131082, 1048596, 4416, 263296, 2099456, 4218880] = true := by
  decide +kernel

/-- `m = 19` with even degrees (two classes, `96 + 192` stars): covers by seven triangles,
`|γ| = 40`. -/
theorem m19_attained :
    pop 1769471 = 19 ∧ pop 3668863 = 19 ∧
    closed 1769471 [4101, 8201, 16401, 524322, 34880, 131712, 1049856] = true ∧
    closed 3668863 [4101, 16401, 32801, 131082, 8768, 2099456, 1376256] = true := by
  decide +kernel

/-- `m = 18` with even degrees and a partition into triangles (four classes,
`192 + 48 + 192 + 16` stars): `|γ| = 36`. -/
theorem m18_attained :
    pop 3537407 = 18 ∧ pop 3583999 = 18 ∧ pop 3603199 = 18 ∧ pop 6664191 = 18 ∧
    closed 3537407 [8201, 262162, 2097188, 34880, 65920, 1069056] = true ∧
    closed 3583999 [8201, 262162, 2097188, 34880, 131712, 1049856] = true ∧
    closed 3603199 [8201, 262162, 2097188, 34880, 131712, 1069056] = true ∧
    closed 6664191 [8201, 262162, 2097188, 34880, 65920, 4195840] = true := by
  decide +kernel

/-- `m = 18` with even degrees and no partition (six classes, `192 + 48 + 96 + 96 + 16 + 96`
stars): no cover by seven triangles, so `q ≥ 22` and `|γ| ≥ 40`. -/
theorem m18_nopart :
    pop 1834623 = 18 ∧ pop 3514367 = 18 ∧ pop 3653439 = 18 ∧ pop 6683391 = 18 ∧
    pop 6725631 = 18 ∧ pop 6748671 = 18 ∧
    cover 7 1834623 0 0 [] = false ∧ cover 7 3514367 0 0 [] = false ∧
    cover 7 3653439 0 0 [] = false ∧ cover 7 6683391 0 0 [] = false ∧
    cover 7 6725631 0 0 [] = false ∧ cover 7 6748671 0 0 [] = false := by
  decide +kernel

/-- The class sizes add up: `24`, `24 + 96 = 120`, `6 + 48 + 48 = 102`, `192 + 192 + 384 = 768`,
`96 + 192 = 288`, `192 + 48 + 192 + 16 = 448` and `192 + 48 + 96 + 96 + 16 + 96 = 544`. -/
theorem class_sizes :
    24 + 96 = 120 ∧ 6 + 48 + 48 = 102 ∧ 192 + 192 + 384 = 768 ∧ 96 + 192 = 288 ∧
    192 + 48 + 192 + 16 = 448 ∧ 192 + 48 + 96 + 96 + 16 + 96 = 544 ∧ 448 + 544 = 992 := by
  norm_num

end YangMills.PartialStarClosure
