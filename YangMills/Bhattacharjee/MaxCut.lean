import Mathlib

/-!
# Bhattacharjee's 24-cell max-cut identity and corner-overlap bound

The star graph of the decimations of four-dimensional lattice Yang–Mills theory: the even sites
`V = D₄/LZ⁴` of the torus `(ℤ/L)⁴`, with `x ~ x + r` for the `24` roots
`R = {e_σ + e_τ : |σ| ≠ |τ|} = {±e_μ ± e_ν : μ < ν}` of `D₄` (the vertices of the 24-cell); an edge
`{x, x + r}` is the plaquette with the even corners `x` and `x + r`. A decimation pattern is a
partition of `V` into two classes (integrated and kept), here a map `c : V → Bool`.

* `mem_R_iff`, `R_card` : the root set, `|R| = 24`.
* `gamma_regular`, `gamma_iff_sub` : the neighbourhood graph `Γ` on `R` (`r ~ r'` iff
  `⟨r, r'⟩ = 1`, iff `r' - r ∈ R`) is `8`-regular (Lemma `lem:nbhd` (b)).
* `indep_card_le`, `indep_eight` : Lemma `lem:nbhd` (c): the independence number of `Γ` is `8`,
  and the three frames `F₁, F₂, F₃` (the three 16-cells in the 24-cell) are its only independent
  sets of size `8`. The proof covers `R` by eight triangles of `Γ` and checks the `3⁸` transversals.
* `maxcut_identity` : **Bhattacharjee's 24-cell max-cut identity** (Theorem `thm:maxcut`) for the
  Cayley graph of any finite abelian group with connection set the image of `R`; with `T^ord` the
  number of triples `(x, r, r')`, `⟨r, r'⟩ = 1`, with `x, x + r, x + r'` in one class,
  `12 Σₓ m(x) = 96 |V| + T^ord`.
* `torus_maxcut` : the identity on the even sites of `(ℤ/L)⁴` for every even `L`.
* `rootMap_injOn`, `starAdj_iff`, `Tord_eq_triOrd`, `m_eq_neighbours` : for `L ≥ 4` the `24` points
  `x + r` are distinct, `x + r ~ x + r'` iff `⟨r, r'⟩ = 1` (Lemma `lem:nbhd` (a)), `T^ord` is the
  number of ordered monochromatic triangles of the star graph and `m(x)` the number of same-class
  neighbours.
* `torus_maxcut_triangles` : the identity in the words of the paper,
  `12 Σₓ m(x) = 96 |V| + 6 T_mono`, i.e. `Σₓ m(x) = 8|V| + T_mono/2`, for every even `L ≥ 4`.
* `exists_heavy_site`, `equality_frames` : if the pattern has a monochromatic triangle, some site
  has more than `8` same-class neighbours; if it has none, every site sees exactly a frame
  (`S(x) ∈ {F₁, F₂, F₃}`, the local step of the equality case of Theorem `thm:maxcut`).
* `corner_overlap`, `corner_overlap_zero`, `corner_overlap_half` : **Bhattacharjee's
  corner-overlap bound** (Proposition `prop:overlap`): for every set `W_v` of edges of the
  cocktail-party graph `K_{2,2,2,2}` on the eight directions, `δ(v) + s(v) = 24 - Δ(W_v) ≥ 18`;
  `δ = 0` forces a direction `a` on every corner, `s ≥ 18` and no corner at `-a`; the half
  decimation (`W_v = K_{4,4}`) has `δ = 12`, `s = 8`.

The identification of the corner double counting (G2) and of `p(i)` with the Dobrushin entries is
in the paper.
-/

namespace YangMills.Bhattacharjee.MaxCut

/-! ## Roots of `D₄` -/

/-- Vectors of `ℤ⁴`. -/
abbrev V4 := ℤ × ℤ × ℤ × ℤ

/-- The Euclidean inner product on `ℤ⁴`. -/
def dot (x y : V4) : ℤ := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2

/-- The directions `σ ∈ {±1, …, ±4}`, as (axis, sign). -/
abbrev Dir := Fin 4 × Bool

/-- The unit vector `e_σ` (`e_{-μ} = -e_μ`). -/
def unit (σ : Dir) : V4 :=
  let s : ℤ := if σ.2 then 1 else -1
  (if σ.1 = 0 then s else 0, if σ.1 = 1 then s else 0, if σ.1 = 2 then s else 0,
    if σ.1 = 3 then s else 0)

/-- The 24 roots of `D₄`. -/
def rootList : List V4 :=
  [(-1, -1, 0, 0), (-1, 0, -1, 0), (-1, 0, 0, -1), (-1, 0, 0, 1), (-1, 0, 1, 0), (-1, 1, 0, 0),
   (0, -1, -1, 0), (0, -1, 0, -1), (0, -1, 0, 1), (0, -1, 1, 0), (0, 0, -1, -1), (0, 0, -1, 1),
   (0, 0, 1, -1), (0, 0, 1, 1), (0, 1, -1, 0), (0, 1, 0, -1), (0, 1, 0, 1), (0, 1, 1, 0),
   (1, -1, 0, 0), (1, 0, -1, 0), (1, 0, 0, -1), (1, 0, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0)]

/-- The root set `R`. -/
def R : Finset V4 := rootList.toFinset

theorem R_card : R.card = 24 := by decide +kernel

/-- `R = {e_σ + e_τ : |σ| ≠ |τ|}`. -/
theorem mem_R_iff (x : V4) : x ∈ R ↔ ∃ σ τ : Dir, σ.1 ≠ τ.1 ∧ x = unit σ + unit τ := by
  have h1 : ∀ x ∈ R, ∃ σ τ : Dir, σ.1 ≠ τ.1 ∧ x = unit σ + unit τ := by decide +kernel
  have h2 : ∀ σ τ : Dir, σ.1 ≠ τ.1 → unit σ + unit τ ∈ R := by decide +kernel
  constructor
  · exact h1 x
  · rintro ⟨σ, τ, h, rfl⟩
    exact h2 σ τ h

/-! ## The neighbourhood graph `Γ` -/

/-- Lemma `lem:nbhd` (b): `Γ` is `8`-regular. -/
theorem gamma_regular : ∀ r ∈ R, (R.filter (fun r' => dot r r' = 1)).card = 8 := by decide +kernel

theorem gamma_regular' : ∀ r' ∈ R, (R.filter (fun r => dot r r' = 1)).card = 8 := by decide +kernel

/-- For roots, `⟨r, r'⟩ = 1` iff `r' - r ∈ R`. -/
theorem gamma_iff_sub : ∀ r ∈ R, ∀ r' ∈ R, (r' - r ∈ R ↔ dot r r' = 1) := by decide +kernel

/-- The ordered edges of `Γ`: `192 = 2 · 96` of them. -/
def P : Finset (V4 × V4) := (R ×ˢ R).filter (fun p => dot p.1 p.2 = 1)

theorem P_card : P.card = 192 := by decide +kernel

theorem P_diff_mem : ∀ p ∈ P, p.2 - p.1 ∈ R := by decide +kernel

/-- Every root is the difference `r' - r` of exactly `8` ordered edges of `Γ` (each edge of the
star graph lies in exactly `8` triangles). -/
theorem P_fiber_diff : ∀ ρ ∈ R, (P.filter (fun p => p.2 - p.1 = ρ)).card = 8 := by decide +kernel

/-! ## Independent sets of `Γ` -/

/-- A set of roots is independent in `Γ`. -/
def Indep (S : Finset V4) : Prop := ∀ r ∈ S, ∀ r' ∈ S, dot r r' ≠ 1

instance (S : Finset V4) : Decidable (Indep S) := by unfold Indep; infer_instance

/-- The frame `F₁ = {±e₁ ± e₂, ±e₃ ± e₄}`. -/
def F1 : Finset V4 := {(-1, -1, 0, 0), (-1, 1, 0, 0), (0, 0, -1, -1), (0, 0, -1, 1),
  (0, 0, 1, -1), (0, 0, 1, 1), (1, -1, 0, 0), (1, 1, 0, 0)}

/-- The frame `F₂ = {±e₁ ± e₃, ±e₂ ± e₄}`. -/
def F2 : Finset V4 := {(-1, 0, -1, 0), (-1, 0, 1, 0), (0, -1, 0, -1), (0, -1, 0, 1),
  (0, 1, 0, -1), (0, 1, 0, 1), (1, 0, -1, 0), (1, 0, 1, 0)}

/-- The frame `F₃ = {±e₁ ± e₄, ±e₂ ± e₃}`. -/
def F3 : Finset V4 := {(-1, 0, 0, -1), (-1, 0, 0, 1), (0, -1, -1, 0), (0, -1, 1, 0),
  (0, 1, -1, 0), (0, 1, 1, 0), (1, 0, 0, -1), (1, 0, 0, 1)}

/-- The frames are independent sets of size `8` inside `R`, and they partition `R`. -/
theorem frames_spec :
    F1 ⊆ R ∧ F2 ⊆ R ∧ F3 ⊆ R ∧ F1.card = 8 ∧ F2.card = 8 ∧ F3.card = 8 ∧
      Indep F1 ∧ Indep F2 ∧ Indep F3 ∧ F1 ∪ F2 ∪ F3 = R := by decide +kernel

/-- Eight triangles of `Γ` covering `R`. -/
def triList : List (List V4) :=
  [[(-1, -1, 0, 0), (-1, 0, -1, 0), (-1, 0, 0, -1)], [(-1, 0, 0, 1), (-1, 0, 1, 0), (-1, 1, 0, 0)],
   [(0, -1, -1, 0), (0, -1, 0, -1), (0, 0, -1, -1)], [(0, -1, 0, 1), (0, -1, 1, 0), (0, 0, 1, 1)],
   [(0, 0, -1, 1), (0, 1, -1, 0), (0, 1, 0, 1)], [(0, 0, 1, -1), (0, 1, 0, -1), (0, 1, 1, 0)],
   [(1, -1, 0, 0), (1, 0, -1, 0), (1, 0, 0, -1)], [(1, 0, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0)]]

/-- The `j`-th vertex of the `k`-th triangle. -/
def tri (k : Fin 8) (j : Fin 3) : V4 := (triList.getD k.val []).getD j.val 0

/-- The triangle containing a root. -/
def triOf (r : V4) : Fin 8 :=
  ((List.finRange 8).find? (fun k : Fin 8 => decide (r ∈ triList.getD k.val []))).getD 0

theorem tri_clique : ∀ k : Fin 8, ∀ j j' : Fin 3, j ≠ j' → dot (tri k j) (tri k j') = 1 := by
  decide +kernel

theorem triOf_spec : ∀ r ∈ R, ∃ j : Fin 3, tri (triOf r) j = r := by decide +kernel

theorem tri_mem : ∀ k : Fin 8, ∀ j : Fin 3, tri k j ∈ R := by decide +kernel

theorem tri_inj : ∀ k k' : Fin 8, ∀ j j' : Fin 3, tri k j = tri k' j' → k = k' := by decide +kernel

/-- Two roots of an independent set lie in different triangles. -/
theorem triOf_injOn {S : Finset V4} (hS : S ⊆ R) (hI : Indep S) : Set.InjOn triOf S := by
  intro r hr r' hr' h
  by_contra hne
  obtain ⟨j, hj⟩ := triOf_spec r (hS hr)
  obtain ⟨j', hj'⟩ := triOf_spec r' (hS hr')
  have hjj : j ≠ j' := by
    rintro rfl
    rw [h] at hj
    exact hne (hj.symm.trans hj')
  have hc := tri_clique (triOf r) j j' hjj
  rw [hj, h, hj'] at hc
  exact hI r hr r' hr' hc

/-- Lemma `lem:nbhd` (c), first part: an independent set of `Γ` has at most `8` roots. -/
theorem indep_card_le {S : Finset V4} (hS : S ⊆ R) (hI : Indep S) : S.card ≤ 8 := by
  have := Finset.card_le_card_of_injOn triOf (fun _ _ => Finset.mem_univ _) (triOf_injOn hS hI)
  simpa using this

/-- Part `(0, 0, 0)` of the transversal check. -/
theorem transversals_000 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![0, 0, 0, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![0, 0, 0, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![0, 0, 0, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![0, 0, 0, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(0, 0, 1)` of the transversal check. -/
theorem transversals_001 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![0, 0, 1, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![0, 0, 1, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![0, 0, 1, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![0, 0, 1, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(0, 0, 2)` of the transversal check. -/
theorem transversals_002 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![0, 0, 2, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![0, 0, 2, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![0, 0, 2, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![0, 0, 2, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(0, 1, 0)` of the transversal check. -/
theorem transversals_010 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![0, 1, 0, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![0, 1, 0, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![0, 1, 0, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![0, 1, 0, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(0, 1, 1)` of the transversal check. -/
theorem transversals_011 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![0, 1, 1, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![0, 1, 1, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![0, 1, 1, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![0, 1, 1, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(0, 1, 2)` of the transversal check. -/
theorem transversals_012 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![0, 1, 2, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![0, 1, 2, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![0, 1, 2, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![0, 1, 2, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(0, 2, 0)` of the transversal check. -/
theorem transversals_020 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![0, 2, 0, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![0, 2, 0, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![0, 2, 0, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![0, 2, 0, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(0, 2, 1)` of the transversal check. -/
theorem transversals_021 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![0, 2, 1, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![0, 2, 1, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![0, 2, 1, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![0, 2, 1, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(0, 2, 2)` of the transversal check. -/
theorem transversals_022 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![0, 2, 2, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![0, 2, 2, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![0, 2, 2, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![0, 2, 2, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(1, 0, 0)` of the transversal check. -/
theorem transversals_100 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![1, 0, 0, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![1, 0, 0, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![1, 0, 0, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![1, 0, 0, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(1, 0, 1)` of the transversal check. -/
theorem transversals_101 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![1, 0, 1, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![1, 0, 1, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![1, 0, 1, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![1, 0, 1, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(1, 0, 2)` of the transversal check. -/
theorem transversals_102 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![1, 0, 2, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![1, 0, 2, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![1, 0, 2, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![1, 0, 2, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(1, 1, 0)` of the transversal check. -/
theorem transversals_110 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![1, 1, 0, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![1, 1, 0, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![1, 1, 0, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![1, 1, 0, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(1, 1, 1)` of the transversal check. -/
theorem transversals_111 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![1, 1, 1, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![1, 1, 1, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![1, 1, 1, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![1, 1, 1, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(1, 1, 2)` of the transversal check. -/
theorem transversals_112 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![1, 1, 2, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![1, 1, 2, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![1, 1, 2, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![1, 1, 2, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(1, 2, 0)` of the transversal check. -/
theorem transversals_120 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![1, 2, 0, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![1, 2, 0, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![1, 2, 0, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![1, 2, 0, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(1, 2, 1)` of the transversal check. -/
theorem transversals_121 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![1, 2, 1, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![1, 2, 1, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![1, 2, 1, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![1, 2, 1, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(1, 2, 2)` of the transversal check. -/
theorem transversals_122 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![1, 2, 2, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![1, 2, 2, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![1, 2, 2, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![1, 2, 2, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(2, 0, 0)` of the transversal check. -/
theorem transversals_200 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![2, 0, 0, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![2, 0, 0, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![2, 0, 0, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![2, 0, 0, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(2, 0, 1)` of the transversal check. -/
theorem transversals_201 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![2, 0, 1, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![2, 0, 1, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![2, 0, 1, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![2, 0, 1, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(2, 0, 2)` of the transversal check. -/
theorem transversals_202 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![2, 0, 2, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![2, 0, 2, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![2, 0, 2, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![2, 0, 2, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(2, 1, 0)` of the transversal check. -/
theorem transversals_210 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![2, 1, 0, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![2, 1, 0, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![2, 1, 0, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![2, 1, 0, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(2, 1, 1)` of the transversal check. -/
theorem transversals_211 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![2, 1, 1, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![2, 1, 1, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![2, 1, 1, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![2, 1, 1, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(2, 1, 2)` of the transversal check. -/
theorem transversals_212 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![2, 1, 2, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![2, 1, 2, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![2, 1, 2, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![2, 1, 2, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(2, 2, 0)` of the transversal check. -/
theorem transversals_220 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![2, 2, 0, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![2, 2, 0, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![2, 2, 0, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![2, 2, 0, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(2, 2, 1)` of the transversal check. -/
theorem transversals_221 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![2, 2, 1, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![2, 2, 1, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![2, 2, 1, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![2, 2, 1, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- Part `(2, 2, 2)` of the transversal check. -/
theorem transversals_222 : ∀ j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![2, 2, 2, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![2, 2, 2, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![2, 2, 2, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![2, 2, 2, j3, j4, j5, j6, j7] k)) = F3 := by
  decide +kernel

/-- The finite check behind Lemma `lem:nbhd` (c): among the `3⁸` transversals of the eight
triangles, the independent ones are the three frames (checked in `27` parts by kernel reduction). -/
theorem transversals : ∀ j0 j1 j2 j3 j4 j5 j6 j7 : Fin 3,
    Indep (Finset.univ.image (fun k => tri k (![j0, j1, j2, j3, j4, j5, j6, j7] k))) →
      Finset.univ.image (fun k => tri k (![j0, j1, j2, j3, j4, j5, j6, j7] k)) = F1 ∨
      Finset.univ.image (fun k => tri k (![j0, j1, j2, j3, j4, j5, j6, j7] k)) = F2 ∨
      Finset.univ.image (fun k => tri k (![j0, j1, j2, j3, j4, j5, j6, j7] k)) = F3 := by
  intro j0 j1 j2
  fin_cases j0 <;> fin_cases j1 <;> fin_cases j2
  exacts [transversals_000, transversals_001, transversals_002, transversals_010, transversals_011, transversals_012, transversals_020, transversals_021, transversals_022, transversals_100, transversals_101, transversals_102, transversals_110, transversals_111, transversals_112, transversals_120, transversals_121, transversals_122, transversals_200, transversals_201, transversals_202, transversals_210, transversals_211, transversals_212, transversals_220, transversals_221, transversals_222]

/-- Lemma `lem:nbhd` (c), second part: `F₁, F₂, F₃` are the only independent sets of `Γ` of
size `8`. -/
theorem indep_eight {S : Finset V4} (hS : S ⊆ R) (hI : Indep S) (h8 : S.card = 8) :
    S = F1 ∨ S = F2 ∨ S = F3 := by
  -- every triangle meets `S`
  have hsurj : ∀ k : Fin 8, ∃ j : Fin 3, tri k j ∈ S := by
    have himg : S.image triOf = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn (triOf_injOn hS hI), h8]
      simp
    intro k
    have hk : k ∈ S.image triOf := by rw [himg]; exact Finset.mem_univ _
    obtain ⟨r, hr, hrk⟩ := Finset.mem_image.1 hk
    obtain ⟨j, hj⟩ := triOf_spec r (hS hr)
    exact ⟨j, by rw [← hrk, hj]; exact hr⟩
  choose j hj using hsurj
  have hsub : Finset.univ.image (fun k => tri k (j k)) ⊆ S := by
    intro r hr
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hr
    exact hj k
  have hcard : (Finset.univ.image (fun k => tri k (j k))).card = 8 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro k k' h
      exact tri_inj k k' (j k) (j k') h
  have heq : Finset.univ.image (fun k => tri k (j k)) = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, h8])
  have hfun : (fun k => tri k (![j 0, j 1, j 2, j 3, j 4, j 5, j 6, j 7] k)) =
      (fun k => tri k (j k)) := by
    funext k
    fin_cases k <;> rfl
  have hI' : Indep (Finset.univ.image (fun k => tri k (j k))) := by rw [heq]; exact hI
  have := transversals (j 0) (j 1) (j 2) (j 3) (j 4) (j 5) (j 6) (j 7)
  rw [hfun] at this
  rw [← heq]
  exact this hI'

/-! ## The max-cut identity -/

section Identity

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- `m(x)`: the number of roots `r` with `x + r` in the class of `x`. -/
def m (c : G → Bool) (ι : V4 → G) (x : G) : ℕ := (R.filter (fun r => c (x + ι r) = c x)).card

/-- The set `S(x)` of roots leading to the class of `x`. -/
def sameSet (c : G → Bool) (ι : V4 → G) (x : G) : Finset V4 := R.filter (fun r => c (x + ι r) = c x)

/-- `T^ord`: the triples `(x, r, r')` with `⟨r, r'⟩ = 1` and `x, x + r, x + r'` in one class. -/
def Tord (c : G → Bool) (ι : V4 → G) : ℕ :=
  ((Finset.univ : Finset G) ×ˢ P).filter
    (fun q => c (q.1 + ι q.2.1) = c q.1 ∧ c (q.1 + ι q.2.2) = c q.1) |>.card

theorem sum_P_fst (f : V4 → ℕ) : ∑ p ∈ P, f p.1 = 8 * ∑ r ∈ R, f r := by
  rw [P, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have := Finset.sum_filter (s := R) (p := fun r' => dot r r' = 1) (fun _ => f r)
  rw [← this, Finset.sum_const, smul_eq_mul, gamma_regular r hr]

theorem sum_P_snd (f : V4 → ℕ) : ∑ p ∈ P, f p.2 = 8 * ∑ r ∈ R, f r := by
  rw [P, Finset.sum_filter, Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r' hr' => ?_)
  have := Finset.sum_filter (s := R) (p := fun r => dot r r' = 1) (fun _ => f r')
  rw [← this, Finset.sum_const, smul_eq_mul, gamma_regular' r' hr']

theorem sum_P_diff (F : V4 → ℕ) : ∑ p ∈ P, F (p.2 - p.1) = 8 * ∑ ρ ∈ R, F ρ := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V4 × V4 => p.2 - p.1) P_diff_mem,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ρ hρ => ?_)
  rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const,
    smul_eq_mul, P_fiber_diff ρ hρ]

/-- **Bhattacharjee's 24-cell max-cut identity** (Theorem `thm:maxcut`), in ordered form, for the
Cayley graph of a finite abelian group `G` with connection set `ι(R)`, where `ι` is additive on the
edges of `Γ`: for every two-class pattern `c`, `12 Σₓ m(x) = 96 |G| + T^ord`. -/
theorem maxcut_identity (ι : V4 → G) (hι : ∀ p ∈ P, ι p.2 = ι p.1 + ι (p.2 - p.1))
    (c : G → Bool) : 12 * ∑ x, m c ι x = 96 * Fintype.card G + Tord c ι := by
  let b : G → G → ℕ := fun u v => if c u = c v then 1 else 0
  let mono : G → V4 × V4 → ℕ := fun x p =>
    if c (x + ι p.1) = c x ∧ c (x + ι p.2) = c x then 1 else 0
  have htrip : ∀ x p, b (x + ι p.1) x + b (x + ι p.2) x + b (x + ι p.2) (x + ι p.1) =
      1 + 2 * mono x p := by
    intro x p
    simp only [b, mono]
    cases c x <;> cases c (x + ι p.1) <;> cases c (x + ι p.2) <;> simp
  have hm : ∀ x, m c ι x = ∑ r ∈ R, b (x + ι r) x := by
    intro x
    simp only [m, b, Finset.card_filter]
  have hT : Tord c ι = ∑ x, ∑ p ∈ P, mono x p := by
    simp only [Tord, mono, Finset.card_filter, Finset.sum_product]
  -- the three terms
  have h1 : ∑ x, ∑ p ∈ P, b (x + ι p.1) x = 8 * ∑ x, m c ι x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by rw [sum_P_fst (fun r => b (x + ι r) x), hm])
  have h2 : ∑ x, ∑ p ∈ P, b (x + ι p.2) x = 8 * ∑ x, m c ι x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x _ => by rw [sum_P_snd (fun r => b (x + ι r) x), hm])
  have h3 : ∑ x, ∑ p ∈ P, b (x + ι p.2) (x + ι p.1) = 8 * ∑ x, m c ι x := by
    rw [Finset.sum_comm]
    have hre : ∀ p ∈ P, ∑ x, b (x + ι p.2) (x + ι p.1) = ∑ y, b (y + ι (p.2 - p.1)) y := by
      intro p hp
      have := Equiv.sum_comp (Equiv.addRight (ι p.1)) (fun y => b (y + ι (p.2 - p.1)) y)
      rw [← this]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [Equiv.coe_addRight]
      rw [hι p hp, add_assoc]
    rw [Finset.sum_congr rfl hre, sum_P_diff (fun ρ => ∑ y, b (y + ι ρ) y), Finset.sum_comm]
    exact congrArg (8 * ·) (Finset.sum_congr rfl (fun x _ => (hm x).symm))
  have htot : ∑ x, ∑ p ∈ P, (b (x + ι p.1) x + b (x + ι p.2) x + b (x + ι p.2) (x + ι p.1)) =
      ∑ x, ∑ p ∈ P, (1 + 2 * mono x p) :=
    Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun p _ => htrip x p))
  simp only [Finset.sum_add_distrib] at htot
  rw [h1, h2, h3] at htot
  simp only [Finset.sum_const, P_card, smul_eq_mul, Finset.card_univ, ← Finset.mul_sum] at htot
  rw [hT]
  omega

/-- If the pattern has a monochromatic triangle, some site has more than `8` same-class
neighbours (Corollary `cor:three`: a link with at least three same-class plaquettes). -/
theorem exists_heavy_site [Nonempty G] (ι : V4 → G) (hι : ∀ p ∈ P, ι p.2 = ι p.1 + ι (p.2 - p.1))
    (c : G → Bool) (hT : 0 < Tord c ι) : ∃ x, 8 < m c ι x := by
  by_contra h
  rw [not_exists] at h
  have hle : ∑ x, m c ι x ≤ ∑ _x : G, 8 := Finset.sum_le_sum (fun x _ => not_lt.1 (h x))
  have := maxcut_identity ι hι c
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

/-- The local step of the equality case of Theorem `thm:maxcut`: if no triangle is
monochromatic, then at every site the roots leading to its own class form a frame,
`S(x) ∈ {F₁, F₂, F₃}`, and `m(x) = 8`. -/
theorem equality_frames (ι : V4 → G) (hι : ∀ p ∈ P, ι p.2 = ι p.1 + ι (p.2 - p.1))
    (c : G → Bool) (hT : Tord c ι = 0) (x : G) :
    sameSet c ι x = F1 ∨ sameSet c ι x = F2 ∨ sameSet c ι x = F3 := by
  have hsub : ∀ y, sameSet c ι y ⊆ R := fun y => Finset.filter_subset _ _
  have hind : ∀ y, Indep (sameSet c ι y) := by
    intro y r hr r' hr' hdot
    have hr1 := Finset.mem_filter.1 hr
    have hr2 := Finset.mem_filter.1 hr'
    have hmem : (y, (r, r')) ∈ ((Finset.univ : Finset G) ×ˢ P).filter
        (fun q => c (q.1 + ι q.2.1) = c q.1 ∧ c (q.1 + ι q.2.2) = c q.1) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, hr1.2, hr2.2⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hr1.1, hr2.1⟩, hdot⟩
    have hpos := Finset.card_pos.2 ⟨_, hmem⟩
    unfold Tord at hT
    omega
  have hle : ∀ y, m c ι y ≤ 8 := fun y => indep_card_le (hsub y) (hind y)
  have hid := maxcut_identity ι hι c
  rw [hT] at hid
  have hsum : ∑ y, m c ι y = ∑ _y : G, 8 := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  have heq := (Finset.sum_eq_sum_iff_of_le (fun y _ => hle y)).1 hsum x (Finset.mem_univ _)
  exact indep_eight (hsub x) (hind x) heq

end Identity

/-! ## The torus `D₄/LZ⁴` -/

/-- The even sites of `(ℤ/L)⁴`, `L` even: the sites with even coordinate sum. -/
def evenSites (L : ℕ) (hL : 2 ∣ L) : AddSubgroup (ZMod L × ZMod L × ZMod L × ZMod L) where
  carrier := {x | ZMod.castHom hL (ZMod 2) (x.1 + x.2.1 + x.2.2.1 + x.2.2.2) = 0}
  zero_mem' := by
    show ZMod.castHom hL (ZMod 2) ((0 : ZMod L × ZMod L × ZMod L × ZMod L).1 + (0 : ZMod L × ZMod L ×
      ZMod L × ZMod L).2.1 + (0 : ZMod L × ZMod L × ZMod L × ZMod L).2.2.1 +
      (0 : ZMod L × ZMod L × ZMod L × ZMod L).2.2.2) = 0
    simp
  add_mem' := by
    intro a b ha hb
    have ha' : ZMod.castHom hL (ZMod 2) (a.1 + a.2.1 + a.2.2.1 + a.2.2.2) = 0 := ha
    have hb' : ZMod.castHom hL (ZMod 2) (b.1 + b.2.1 + b.2.2.1 + b.2.2.2) = 0 := hb
    show ZMod.castHom hL (ZMod 2) ((a + b).1 + (a + b).2.1 + (a + b).2.2.1 + (a + b).2.2.2) = 0
    have e : (a + b).1 + (a + b).2.1 + (a + b).2.2.1 + (a + b).2.2.2 =
        (a.1 + a.2.1 + a.2.2.1 + a.2.2.2) + (b.1 + b.2.1 + b.2.2.1 + b.2.2.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    rw [e, map_add, ha', hb', add_zero]
  neg_mem' := by
    intro a ha
    have ha' : ZMod.castHom hL (ZMod 2) (a.1 + a.2.1 + a.2.2.1 + a.2.2.2) = 0 := ha
    show ZMod.castHom hL (ZMod 2) ((-a).1 + (-a).2.1 + (-a).2.2.1 + (-a).2.2.2) = 0
    have e : (-a).1 + (-a).2.1 + (-a).2.2.1 + (-a).2.2.2 = -(a.1 + a.2.1 + a.2.2.1 + a.2.2.2) := by
      simp only [Prod.fst_neg, Prod.snd_neg]; ring
    rw [e, map_neg, ha', neg_zero]

/-- The reduction of a vector of `ℤ⁴` modulo `L`. -/
def red (L : ℕ) (r : V4) : ZMod L × ZMod L × ZMod L × ZMod L :=
  ((r.1 : ZMod L), (r.2.1 : ZMod L), (r.2.2.1 : ZMod L), (r.2.2.2 : ZMod L))

theorem red_sub (L : ℕ) (r r' : V4) : red L (r' - r) = red L r' - red L r := by
  simp [red]

theorem R_even : ∀ r ∈ R, (2 : ℤ) ∣ r.1 + r.2.1 + r.2.2.1 + r.2.2.2 := by decide +kernel

theorem red_mem (L : ℕ) (hL : 2 ∣ L) {r : V4} (hr : r ∈ R) : red L r ∈ evenSites L hL := by
  show ZMod.castHom hL (ZMod 2) ((r.1 : ZMod L) + r.2.1 + r.2.2.1 + r.2.2.2) = 0
  have : ((r.1 : ZMod L) + r.2.1 + r.2.2.1 + r.2.2.2) =
      ((r.1 + r.2.1 + r.2.2.1 + r.2.2.2 : ℤ) : ZMod L) := by push_cast; ring
  rw [this, map_intCast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (R_even r hr)

/-- The roots as elements of the even sites (`0` off the roots). -/
noncomputable def rootMap (L : ℕ) (hL : 2 ∣ L) (r : V4) : evenSites L hL :=
  if h : r ∈ R then ⟨red L r, red_mem L hL h⟩ else 0

theorem rootMap_add (L : ℕ) (hL : 2 ∣ L) :
    ∀ p ∈ P, rootMap L hL p.2 = rootMap L hL p.1 + rootMap L hL (p.2 - p.1) := by
  intro p hp
  have hp' := Finset.mem_filter.1 hp
  have h1 := (Finset.mem_product.1 hp'.1).1
  have h2 := (Finset.mem_product.1 hp'.1).2
  have h3 := P_diff_mem p hp
  simp only [rootMap, dif_pos h1, dif_pos h2, dif_pos h3]
  apply Subtype.ext
  simp only [AddSubgroup.coe_add, red_sub]
  abel

/-- **Bhattacharjee's 24-cell max-cut identity** on the star graph of the torus: for every even
`L` and every decimation pattern `c` of the even sites `V = D₄/LZ⁴`,
`12 Σₓ m(x) = 96 |V| + T^ord`; for `L ≥ 4` this is `Σₓ m(x) = 8 |V| + T_mono/2`
(Theorem `thm:maxcut`). -/
theorem torus_maxcut (L : ℕ) (hL : 2 ∣ L) [Fintype (evenSites L hL)]
    (c : evenSites L hL → Bool) :
    12 * ∑ x, m c (rootMap L hL) x = 96 * Fintype.card (evenSites L hL) + Tord c (rootMap L hL) :=
  maxcut_identity (rootMap L hL) (rootMap_add L hL) c

/-! ## Triangles of the star graph for `L ≥ 4` (Lemma `lem:nbhd` (a)) -/

/-- The star graph on the even sites: `x ~ y` iff `y = x + r` for a root `r`. -/
noncomputable def StarAdj (L : ℕ) (hL : 2 ∣ L) (x y : evenSites L hL) : Prop := ∃ r ∈ R, y = x + rootMap L hL r

noncomputable instance (L : ℕ) (hL : 2 ∣ L) (x y : evenSites L hL) : Decidable (StarAdj L hL x y) := by
  unfold StarAdj; infer_instance

theorem R_small : ∀ r ∈ R, |r.1| ≤ 1 ∧ |r.2.1| ≤ 1 ∧ |r.2.2.1| ≤ 1 ∧ |r.2.2.2| ≤ 1 := by
  decide +kernel

theorem int_eq_zero_of_cast {L : ℕ} (hL4 : 4 ≤ L) {k : ℤ} (hk : |k| ≤ 3) (h : (k : ZMod L) = 0) :
    k = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact Int.eq_zero_of_abs_lt_dvd h (by omega)

/-- A vector of `ℤ⁴` with entries of absolute value at most `3` vanishing modulo `L ≥ 4` is `0`. -/
theorem red_eq_zero {L : ℕ} (hL4 : 4 ≤ L) {z : V4} (h1 : |z.1| ≤ 3) (h2 : |z.2.1| ≤ 3)
    (h3 : |z.2.2.1| ≤ 3) (h4 : |z.2.2.2| ≤ 3) (h : red L z = 0) : z = 0 := by
  simp only [red, Prod.mk_eq_zero] at h
  obtain ⟨e1, e2, e3, e4⟩ := h
  have := int_eq_zero_of_cast hL4 h1 e1
  have := int_eq_zero_of_cast hL4 h2 e2
  have := int_eq_zero_of_cast hL4 h3 e3
  have := int_eq_zero_of_cast hL4 h4 e4
  ext <;> simp_all

theorem rootMap_val {L : ℕ} {hL : 2 ∣ L} {r : V4} (hr : r ∈ R) :
    (rootMap L hL r : ZMod L × ZMod L × ZMod L × ZMod L) = red L r := by
  simp [rootMap, hr]

/-- For `L ≥ 4` the roots are distinct modulo `L` (the star graph is `24`-regular). -/
theorem rootMap_injOn {L : ℕ} (hL : 2 ∣ L) (hL4 : 4 ≤ L) {r r' : V4} (hr : r ∈ R) (hr' : r' ∈ R)
    (h : rootMap L hL r = rootMap L hL r') : r = r' := by
  have hv := congrArg Subtype.val h
  rw [rootMap_val hr, rootMap_val hr'] at hv
  have h0 : red L (r - r') = 0 := by rw [red_sub, hv, sub_self]
  obtain ⟨a1, a2, a3, a4⟩ := R_small r hr
  obtain ⟨b1, b2, b3, b4⟩ := R_small r' hr'
  have := red_eq_zero hL4 (z := r - r') (by simp only [Prod.fst_sub]; rw [abs_le] at *; omega)
    (by simp only [Prod.snd_sub, Prod.fst_sub]; rw [abs_le] at *; omega)
    (by simp only [Prod.snd_sub, Prod.fst_sub]; rw [abs_le] at *; omega)
    (by simp only [Prod.snd_sub]; rw [abs_le] at *; omega) h0
  exact sub_eq_zero.1 this

/-- Lemma `lem:nbhd` (a): for `L ≥ 4` and roots `r, r'`, the sites `x + r` and `x + r'` are adjacent
in the star graph iff `⟨r, r'⟩ = 1`. -/
theorem starAdj_iff {L : ℕ} (hL : 2 ∣ L) (hL4 : 4 ≤ L) (x : evenSites L hL) {r r' : V4}
    (hr : r ∈ R) (hr' : r' ∈ R) :
    StarAdj L hL (x + rootMap L hL r) (x + rootMap L hL r') ↔ dot r r' = 1 := by
  constructor
  · rintro ⟨ρ, hρ, hxρ⟩
    have hv : rootMap L hL r' = rootMap L hL r + rootMap L hL ρ := by
      rw [add_assoc] at hxρ; exact add_left_cancel hxρ
    have hv' := congrArg Subtype.val hv
    simp only [AddSubgroup.coe_add, rootMap_val hr, rootMap_val hr', rootMap_val hρ] at hv'
    have h0 : red L (r' - r - ρ) = 0 := by rw [red_sub, red_sub, hv']; abel
    obtain ⟨a1, a2, a3, a4⟩ := R_small r hr
    obtain ⟨b1, b2, b3, b4⟩ := R_small r' hr'
    obtain ⟨c1, c2, c3, c4⟩ := R_small ρ hρ
    have hz := red_eq_zero hL4 (z := r' - r - ρ)
      (by simp only [Prod.fst_sub]; rw [abs_le] at *; omega)
      (by simp only [Prod.snd_sub, Prod.fst_sub]; rw [abs_le] at *; omega)
      (by simp only [Prod.snd_sub, Prod.fst_sub]; rw [abs_le] at *; omega)
      (by simp only [Prod.snd_sub]; rw [abs_le] at *; omega) h0
    have hsub : r' - r = ρ := by rw [sub_sub, sub_eq_zero] at hz; rw [hz]; abel
    exact (gamma_iff_sub r hr r' hr').1 (hsub ▸ hρ)
  · intro hdot
    have hP : (r, r') ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hr, hr'⟩, hdot⟩
    refine ⟨r' - r, P_diff_mem _ hP, ?_⟩
    rw [add_assoc, ← rootMap_add L hL _ hP]

/-- The ordered monochromatic triangles `(x, y, z)` of the star graph (pairwise adjacent, all in
the class of `x`); each monochromatic triangle is counted `6` times. -/
noncomputable def triOrd (L : ℕ) (hL : 2 ∣ L) [Fintype (evenSites L hL)] (c : evenSites L hL → Bool) : ℕ :=
  ((Finset.univ : Finset (evenSites L hL × evenSites L hL × evenSites L hL)).filter
    (fun q => StarAdj L hL q.1 q.2.1 ∧ StarAdj L hL q.1 q.2.2 ∧ StarAdj L hL q.2.1 q.2.2 ∧
      c q.2.1 = c q.1 ∧ c q.2.2 = c q.1)).card

/-- For `L ≥ 4`, `T^ord` is the number of ordered monochromatic triangles of the star graph. -/
theorem Tord_eq_triOrd (L : ℕ) (hL : 2 ∣ L) (hL4 : 4 ≤ L) [Fintype (evenSites L hL)]
    (c : evenSites L hL → Bool) : Tord c (rootMap L hL) = triOrd L hL c := by
  unfold Tord triOrd
  refine Finset.card_bij (fun q _ => (q.1, q.1 + rootMap L hL q.2.1, q.1 + rootMap L hL q.2.2))
    ?_ ?_ ?_
  · intro q hq
    obtain ⟨hq1, hc1, hc2⟩ := Finset.mem_filter.1 hq
    obtain ⟨-, hqP⟩ := Finset.mem_product.1 hq1
    obtain ⟨hqR, hdot⟩ := Finset.mem_filter.1 hqP
    obtain ⟨hr, hr'⟩ := Finset.mem_product.1 hqR
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨q.2.1, hr, rfl⟩, ⟨q.2.2, hr', rfl⟩,
      (starAdj_iff hL hL4 q.1 hr hr').2 hdot, hc1, hc2⟩
  · intro q hq q' hq' h
    obtain ⟨hq1, -, -⟩ := Finset.mem_filter.1 hq
    obtain ⟨hq1', -, -⟩ := Finset.mem_filter.1 hq'
    obtain ⟨hr, hr'⟩ := Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_product.1 hq1).2).1
    obtain ⟨hs, hs'⟩ := Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_product.1 hq1').2).1
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h1] at h2 h3
    have e2 := rootMap_injOn hL hL4 hr hs (add_left_cancel h2)
    have e3 := rootMap_injOn hL hL4 hr' hs' (add_left_cancel h3)
    exact Prod.ext h1 (Prod.ext e2 e3)
  · intro t ht
    obtain ⟨-, ⟨r, hr, hy⟩, ⟨r', hr', hz⟩, hyz, hc1, hc2⟩ := Finset.mem_filter.1 ht
    have hdot : dot r r' = 1 := by
      rw [hy, hz] at hyz
      exact (starAdj_iff hL hL4 t.1 hr hr').1 hyz
    refine ⟨(t.1, (r, r')), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hr, hr'⟩, hdot⟩⟩, ?_, ?_⟩, ?_⟩
    · simp only; rw [← hy]; exact hc1
    · simp only; rw [← hz]; exact hc2
    · simp only; rw [← hy, ← hz]

/-- For `L ≥ 4`, `m(x)` is the number of neighbours of `x` in the star graph in the class of `x`. -/
theorem m_eq_neighbours (L : ℕ) (hL : 2 ∣ L) (hL4 : 4 ≤ L) [Fintype (evenSites L hL)]
    (c : evenSites L hL → Bool) (x : evenSites L hL) :
    m c (rootMap L hL) x = (Finset.univ.filter (fun y => StarAdj L hL x y ∧ c y = c x)).card := by
  unfold m
  refine Finset.card_bij (fun r _ => x + rootMap L hL r) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hrR, hc⟩ := Finset.mem_filter.1 hr
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨r, hrR, rfl⟩, hc⟩
  · intro r hr r' hr' h
    exact rootMap_injOn hL hL4 (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr').1
      (add_left_cancel h)
  · intro y hy
    obtain ⟨-, ⟨r, hr, rfl⟩, hc⟩ := Finset.mem_filter.1 hy
    exact ⟨r, Finset.mem_filter.2 ⟨hr, hc⟩, rfl⟩

/-- **Bhattacharjee's 24-cell max-cut identity** (Theorem `thm:maxcut`) on the star graph of the
torus `D₄/LZ⁴`, `L ≥ 4` even, for every decimation pattern: with `m(x)` the number of same-class
neighbours of `x` and `T₆` the number of ordered monochromatic triangles (`T₆ = 6 T_mono`),
`12 Σₓ m(x) = 96 |V| + T₆`, that is `Σₓ m(x) = 8|V| + T_mono/2`. -/
theorem torus_maxcut_triangles (L : ℕ) (hL : 2 ∣ L) (hL4 : 4 ≤ L) [Fintype (evenSites L hL)]
    (c : evenSites L hL → Bool) :
    12 * ∑ x, (Finset.univ.filter (fun y => StarAdj L hL x y ∧ c y = c x)).card =
      96 * Fintype.card (evenSites L hL) + triOrd L hL c := by
  rw [← Tord_eq_triOrd L hL hL4 c, ← torus_maxcut L hL c]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => (m_eq_neighbours L hL hL4 c x).symm)

/-! ## Bhattacharjee's corner-overlap bound -/

/-- The directions as `Fin 8`: axis `σ / 2`, and `σ` and `σ xor 1` opposite. -/
def opp (a : Fin 8) : Fin 8 := if a.val % 2 = 0 then a + 1 else a - 1

/-- The edges of the cocktail-party graph `K_{2,2,2,2}` on the eight directions (the site graph
`CP` of a star), as pairs `(σ, τ)` with `σ < τ` on different axes. -/
def CP : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun e => e.1 < e.2 ∧ e.1.val / 2 ≠ e.2.val / 2)

theorem CP_card : CP.card = 24 := by decide +kernel

/-- The degree of the direction `a` in a set `W` of edges. -/
def deg (W : Finset (Fin 8 × Fin 8)) (a : Fin 8) : ℕ := (W.filter (fun e => e.1 = a ∨ e.2 = a)).card

theorem CP_deg : ∀ a, deg CP a = 6 := by decide +kernel

/-- The maximum degree `Δ(W)`. -/
def maxDeg (W : Finset (Fin 8 × Fin 8)) : ℕ := Finset.univ.sup (deg W)

/-- The number of corners not containing the direction `a` (charged twice in the gauge `a`). -/
def offDeg (W : Finset (Fin 8 × Fin 8)) (a : Fin 8) : ℕ :=
  (W.filter (fun e => ¬(e.1 = a ∨ e.2 = a))).card

/-- `δ(v)`: the number of corners charged twice in the best gauge `a`. -/
def delta (W : Finset (Fin 8 × Fin 8)) : ℕ := Finset.univ.inf' Finset.univ_nonempty (offDeg W)

/-- `s(v) = 24 - |W_v|`: the number of strong pairs at the kept star. -/
def strong (W : Finset (Fin 8 × Fin 8)) : ℕ := 24 - W.card

theorem filter_not_card (W : Finset (Fin 8 × Fin 8)) (a : Fin 8) :
    offDeg W a = W.card - deg W a := by
  have := Finset.card_filter_add_card_filter_not (s := W) (fun e => e.1 = a ∨ e.2 = a)
  unfold deg offDeg
  omega

theorem delta_eq (W : Finset (Fin 8 × Fin 8)) : delta W = W.card - maxDeg W := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (deg W) Finset.univ_nonempty
  have hmax : maxDeg W = deg W a :=
    le_antisymm (Finset.sup_le (fun b _ => ha b (Finset.mem_univ _)))
      (Finset.le_sup (f := deg W) (Finset.mem_univ a))
  apply le_antisymm
  · refine (Finset.inf'_le _ (Finset.mem_univ a)).trans ?_
    rw [filter_not_card, hmax]
  · refine Finset.le_inf' _ _ (fun b _ => ?_)
    rw [filter_not_card, hmax]
    have := ha b (Finset.mem_univ _)
    omega

theorem deg_le_six {W : Finset (Fin 8 × Fin 8)} (hW : W ⊆ CP) (a : Fin 8) : deg W a ≤ 6 := by
  rw [← CP_deg a]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hW)

/-- **Bhattacharjee's corner-overlap bound** (Proposition `prop:overlap`): for every set `W_v` of
edges of `K_{2,2,2,2}` (the corners of a kept star `v`), `δ(v) + s(v) = 24 - Δ(W_v) ≥ 18`. -/
theorem corner_overlap {W : Finset (Fin 8 × Fin 8)} (hW : W ⊆ CP) :
    delta W + strong W = 24 - maxDeg W ∧ 18 ≤ delta W + strong W := by
  have hcard : W.card ≤ 24 := CP_card ▸ Finset.card_le_card hW
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (deg W) Finset.univ_nonempty
  have hmax : maxDeg W = deg W a :=
    le_antisymm (Finset.sup_le (fun b _ => ha b (Finset.mem_univ _)))
      (Finset.le_sup (f := deg W) (Finset.mem_univ a))
  have hdegW : deg W a ≤ W.card := Finset.card_filter_le _ _
  have h6 := deg_le_six hW a
  rw [delta_eq, strong, hmax]
  omega

theorem CP_opp : ∀ a, ∀ e ∈ CP, (e.1 = a ∨ e.2 = a) → e.1 ≠ opp a ∧ e.2 ≠ opp a := by decide +kernel

/-- Proposition `prop:overlap`, the case `δ(v) = 0`: every corner contains one direction `a`,
`s(v) ≥ 18`, and no corner contains `-a` (the link in direction `-a` has six strong corners). -/
theorem corner_overlap_zero {W : Finset (Fin 8 × Fin 8)} (hW : W ⊆ CP) (h0 : delta W = 0) :
    ∃ a, (∀ e ∈ W, e.1 = a ∨ e.2 = a) ∧ 18 ≤ strong W ∧ ∀ e ∈ W, e.1 ≠ opp a ∧ e.2 ≠ opp a := by
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ (offDeg W) Finset.univ_nonempty
  have hle : offDeg W a ≤ delta W := Finset.le_inf' _ _ (fun b _ => ha b (Finset.mem_univ _))
  rw [h0, Nat.le_zero, offDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hle
  have hall : ∀ e ∈ W, e.1 = a ∨ e.2 = a := fun e he => not_not.1 (hle he)
  have hWa : W = W.filter (fun e => e.1 = a ∨ e.2 = a) :=
    (Finset.filter_true_of_mem hall).symm
  have hcard : W.card ≤ 6 := by
    rw [hWa]; exact deg_le_six hW a
  refine ⟨a, hall, ?_, fun e he => CP_opp a e (hW he) (hall e he)⟩
  unfold strong
  omega

/-- The corners of a kept star of the half decimation: the complete bipartite graph `K_{4,4}`
between `{±1, ±2}` and `{±3, ±4}`. -/
def Whalf : Finset (Fin 8 × Fin 8) := CP.filter (fun e => decide (e.1.val / 2 < 2) ≠ decide (e.2.val / 2 < 2))

/-- Proposition `prop:overlap` for the half decimation: `Δ = 4`, `δ = 12`, `s = 8`,
`δ + s = 20`. -/
theorem corner_overlap_half :
    Whalf ⊆ CP ∧ maxDeg Whalf = 4 ∧ delta Whalf = 12 ∧ strong Whalf = 8 := by decide +kernel

end YangMills.Bhattacharjee.MaxCut
