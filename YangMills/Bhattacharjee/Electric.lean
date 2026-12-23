import Mathlib

/-!
# Bhattacharjee's electric level cutoff: the combinatorial part

In Bhattacharjee's electric level cutoff (Theorem `cl:thm:electric`) the lowest electric level of a
spatial torus `s` is `g_s ε(b)`, where `g_s` is the least number of links of a closed loop in `s`,
and `g_s = 4` when every side of `s` is at least `4`. The lower bound comes from the Gauss law: for a
label `(j_e)` whose summand has a nonzero gauge-invariant part, every site meets none or at least
two links with `j_e ≠ 0` (a single nontrivial representation has no invariant vector), so a nonzero
label has a closed loop in its support. This module formalises the combinatorial part on the torus
`∏ᵢ ℤ/nᵢ`, `i < 3`, with sides `nᵢ ≥ 4`:

* `unit_ne_zero`, `link_determined`, `three_units_ne_zero` : a link is not a loop, two distinct
  links never join the same two sites, and no three links form a closed loop;
* `gauss_support_card` : a nonempty set of links in which no site has exactly one link has at
  least `4` links;
* `electric_level_lower` : hence the level `Σ_e ε_{2j_e+1}` of a nonzero gauge-invariant label is at
  least `4 ε₂` when every `ε_n ≥ ε₂`.

The attainment of the bound (the four links of a plaquette carry the eigenvector `χ_{1/2}(Q_p)`),
the representation theory (the invariant vectors and the Peter–Weyl decomposition) and the
Bessel-ratio bounds `ε_n ≥ ε₂` are proved in the paper and are not formalised here.
-/

namespace YangMills.Bhattacharjee.Electric

variable {n : Fin 3 → ℕ}

/-- The sites of the spatial torus with sides `n 0, n 1, n 2`. -/
abbrev Site (n : Fin 3 → ℕ) := (i : Fin 3) → ZMod (n i)

/-- The unit vector `e_i`. -/
def unit (n : Fin 3 → ℕ) (i : Fin 3) : Site n := Pi.single i 1

/-- A link `(x, i)` joins `x` and `x + e_i`. -/
def ends (f : Site n × Fin 3) : Site n × Site n := (f.1, f.1 + unit n f.2)

/-- The site `v` is an end point of the link `f`. -/
def Meets (v : Site n) (f : Site n × Fin 3) : Prop := v = f.1 ∨ v = f.1 + unit n f.2

instance [∀ i, NeZero (n i)] (v : Site n) (f : Site n × Fin 3) : Decidable (Meets v f) := by
  unfold Meets; infer_instance

theorem unit_apply_self (i : Fin 3) : unit n i i = 1 := by simp [unit]

theorem unit_apply_ne {i j : Fin 3} (h : j ≠ i) : unit n i j = 0 := by simp [unit, h]

/-- An integer of absolute value at most `3` vanishing in `ℤ/m`, `m ≥ 4`, is `0`. -/
theorem int_eq_zero_of_cast {m : ℕ} (hm : 4 ≤ m) {k : ℤ} (hk : |k| ≤ 3) (h : (k : ZMod m) = 0) :
    k = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact Int.eq_zero_of_abs_lt_dvd h (by omega)

/-- `e_i ≠ 0`. -/
theorem unit_ne_zero (hn : ∀ i, 4 ≤ n i) (i : Fin 3) : unit n i ≠ 0 := by
  intro h
  have := congrFun h i
  rw [unit_apply_self, Pi.zero_apply] at this
  have h1 := int_eq_zero_of_cast (hn i) (k := 1) (by norm_num) (by exact_mod_cast this)
  omega

/-- `±e_i ± e_j` with signs `s, t ∈ {±1}` vanishes only for `j = i` and opposite signs. -/
theorem two_unit_ne_zero (hn : ∀ i, 4 ≤ n i) (i j : Fin 3) (s t : ℤ) (hs : s = 1 ∨ s = -1)
    (ht : t = 1 ∨ t = -1) (h : s • unit n i + t • unit n j = 0) : j = i ∧ s + t = 0 := by
  have hi := congrFun h i
  simp only [Pi.add_apply, Pi.smul_apply, unit_apply_self, Pi.zero_apply] at hi
  by_cases hji : j = i
  · subst hji
    rw [unit_apply_self] at hi
    refine ⟨rfl, int_eq_zero_of_cast (hn j) ?_ (by push_cast; simpa using hi)⟩
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num
  · rw [unit_apply_ne (Ne.symm hji)] at hi
    have := int_eq_zero_of_cast (hn i) (k := s) (by rcases hs with rfl | rfl <;> norm_num)
      (by simpa using hi)
    rcases hs with rfl | rfl <;> simp at this

theorem unit_apply (i m : Fin 3) : unit n i m = if m = i then 1 else 0 := by
  by_cases h : m = i
  · subst h; simp [unit]
  · simp [unit, h]

/-- Coordinates of a signed sum of three unit vectors. -/
theorem three_coord (i j k m : Fin 3) (s t u : ℤ) :
    (s • unit n i + t • unit n j + u • unit n k) m =
      (((if m = i then s else 0) + (if m = j then t else 0) + (if m = k then u else 0) : ℤ) :
        ZMod (n m)) := by
  simp only [Pi.add_apply, Pi.smul_apply, unit_apply]
  split_ifs <;> simp

/-- No three signed unit vectors add up to `0`: there is no closed loop of three links. -/
theorem three_units_ne_zero (hn : ∀ i, 4 ≤ n i) (i j k : Fin 3) (s t u : ℤ)
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hu : u = 1 ∨ u = -1) :
    s • unit n i + t • unit n j + u • unit n k ≠ 0 := by
  intro h
  have hc : ∀ m : Fin 3,
      (if m = i then s else 0) + (if m = j then t else 0) + (if m = k then u else 0) = 0 := by
    intro m
    have := congrFun h m
    rw [three_coord, Pi.zero_apply] at this
    refine int_eq_zero_of_cast (hn m) ?_ this
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;>
      split_ifs <;> norm_num
  have hsum : ∑ m : Fin 3, ((if m = i then s else 0) + (if m = j then t else 0) +
      (if m = k then u else 0)) = ∑ _m : Fin 3, (0 : ℤ) := Finset.sum_congr rfl (fun m _ => hc m)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const_zero] at hsum
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;>
    norm_num at hsum

/-- Two sites joined by a link differ by a signed unit vector. -/
theorem meets_both {v w : Site n} {f : Site n × Fin 3} (hv : Meets v f) (hw : Meets w f)
    (hvw : v ≠ w) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w - v = s • unit n f.2 := by
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact absurd rfl hvw
  · exact ⟨1, Or.inl rfl, by simp⟩
  · exact ⟨-1, Or.inr rfl, by simp⟩
  · exact absurd rfl hvw

/-- The two end points of a link are distinct. -/
theorem ends_ne (hn : ∀ i, 4 ≤ n i) (f : Site n × Fin 3) : f.1 ≠ f.1 + unit n f.2 := by
  intro h
  exact unit_ne_zero hn f.2 (by simpa using h.symm)

theorem meets_pair {v w : Site n} {f : Site n × Fin 3} (hvw : v ≠ w) (hv : Meets v f)
    (hw : Meets w f) : (v = f.1 ∧ w = f.1 + unit n f.2) ∨ (v = f.1 + unit n f.2 ∧ w = f.1) := by
  rcases hv with hv | hv <;> rcases hw with hw | hw
  · exact absurd (hv.trans hw.symm) hvw
  · exact Or.inl ⟨hv, hw⟩
  · exact Or.inr ⟨hv, hw⟩
  · exact absurd (hv.trans hw.symm) hvw

/-- Two distinct links never join the same two sites. -/
theorem link_determined (hn : ∀ i, 4 ≤ n i) {f g : Site n × Fin 3} {v w : Site n} (hvw : v ≠ w)
    (hfv : Meets v f) (hfw : Meets w f) (hgv : Meets v g) (hgw : Meets w g) : f = g := by
  obtain ⟨f1, i⟩ := f
  obtain ⟨g1, j⟩ := g
  rcases meets_pair hvw hfv hfw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases meets_pair hvw hgv hgw with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have hfg : f1 = g1 := h1.symm.trans h3
    subst hfg
    have he : unit n i = unit n j := add_left_cancel (h2.symm.trans h4)
    have h0 : (1 : ℤ) • unit n i + (-1 : ℤ) • unit n j = 0 := by rw [he]; simp
    obtain ⟨hji, -⟩ := two_unit_ne_zero hn i j 1 (-1) (Or.inl rfl) (Or.inr rfl) h0
    rw [hji]
  · exfalso
    have e1 : f1 = g1 + unit n j := h1.symm.trans h3
    have e2 : f1 + unit n i = g1 := h2.symm.trans h4
    rw [e1] at e2
    have key : unit n j + unit n i = 0 :=
      add_left_cancel (a := g1) (by rw [add_zero, ← add_assoc]; exact e2)
    obtain ⟨-, h⟩ := two_unit_ne_zero hn j i 1 1 (Or.inl rfl) (Or.inl rfl) (by simpa using key)
    norm_num at h
  · exfalso
    have e1 : g1 = f1 + unit n i := h3.symm.trans h1
    have e2 : g1 + unit n j = f1 := h4.symm.trans h2
    rw [e1] at e2
    have key : unit n i + unit n j = 0 :=
      add_left_cancel (a := f1) (by rw [add_zero, ← add_assoc]; exact e2)
    obtain ⟨-, h⟩ := two_unit_ne_zero hn i j 1 1 (Or.inl rfl) (Or.inl rfl) (by simpa using key)
    norm_num at h
  · have hfg : f1 = g1 := h2.symm.trans h4
    subst hfg
    have he : unit n i = unit n j := add_left_cancel (h1.symm.trans h3)
    have h0 : (1 : ℤ) • unit n i + (-1 : ℤ) • unit n j = 0 := by rw [he]; simp
    obtain ⟨hji, -⟩ := two_unit_ne_zero hn i j 1 (-1) (Or.inl rfl) (Or.inr rfl) h0
    rw [hji]

/-- A site of positive degree in a link set without sites of degree one has a second link. -/
theorem second_link {F : Finset (Site n × Fin 3)} [∀ i, NeZero (n i)]
    (hdeg : ∀ v, (F.filter (Meets v)).card ≠ 1) {v : Site n} {f : Site n × Fin 3} (hf : f ∈ F)
    (hvf : Meets v f) : ∃ g ∈ F, g ≠ f ∧ Meets v g := by
  have hpos : 0 < (F.filter (Meets v)).card := Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨hf, hvf⟩⟩
  have h2 : 1 < (F.filter (Meets v)).card := by have := hdeg v; omega
  obtain ⟨g, hg, hne⟩ := Finset.exists_mem_ne h2 f
  exact ⟨g, (Finset.mem_filter.1 hg).1, hne, (Finset.mem_filter.1 hg).2⟩

/-- The combinatorial core of the Gauss law step of **Bhattacharjee's electric level cutoff**
(Theorem `cl:thm:electric`): on a spatial torus whose sides are all at least `4`, a nonempty set
of links in which no site meets exactly one link has at least `4` links. (The support of a nonzero
label whose summand has a gauge-invariant vector is such a set, so it contains a closed loop, and
`g_s = 4`.) -/
theorem gauss_support_card [∀ i, NeZero (n i)] (hn : ∀ i, 4 ≤ n i) (F : Finset (Site n × Fin 3))
    (hF : F.Nonempty) (hdeg : ∀ v, (F.filter (Meets v)).card ≠ 1) : 4 ≤ F.card := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨f1, hf1⟩ := hF
  have hxy : f1.1 ≠ f1.1 + unit n f1.2 := ends_ne hn f1
  obtain ⟨f2, hf2F, hf21, hxf2⟩ := second_link hdeg hf1 (Or.inl rfl)
  obtain ⟨f3, hf3F, hf31, hyf3⟩ := second_link hdeg hf1 (Or.inr rfl)
  -- the other end point `z` of `f2`
  obtain ⟨z, hzx, hzf2⟩ : ∃ z, z ≠ f1.1 ∧ Meets z f2 := by
    rcases hxf2 with h | h
    · exact ⟨f2.1 + unit n f2.2, fun h' => ends_ne hn f2 (h.symm.trans h'.symm), Or.inr rfl⟩
    · exact ⟨f2.1, fun h' => ends_ne hn f2 (h'.trans h), Or.inl rfl⟩
  have hzy : z ≠ f1.1 + unit n f1.2 := by
    intro h
    exact hf21 (link_determined hn hxy hxf2 (h ▸ hzf2) (Or.inl rfl) (Or.inr rfl))
  have hf23 : f2 ≠ f3 := by
    rintro rfl
    exact hf21 (link_determined hn hxy hxf2 hyf3 (Or.inl rfl) (Or.inr rfl))
  have hsub : ({f1, f2, f3} : Finset (Site n × Fin 3)) ⊆ F := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> assumption
  have hcard3 : ({f1, f2, f3} : Finset (Site n × Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hf23]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hf21, Ne.symm hf31⟩
  have hF3 : F = {f1, f2, f3} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨g, hgF, hg2, hzg⟩ := second_link hdeg hf2F hzf2
  rw [hF3] at hgF
  simp only [Finset.mem_insert, Finset.mem_singleton] at hgF
  rcases hgF with rfl | rfl | rfl
  · rcases hzg with h | h
    · exact hzx h
    · exact hzy h
  · exact hg2 rfl
  · -- a triangle `x, y, z`
    obtain ⟨s2, hs2, h2⟩ := meets_both hzf2 hxf2 hzx
    obtain ⟨s3, hs3, h3⟩ := meets_both hyf3 hzg hzy.symm
    have h0 : (1 : ℤ) • unit n f1.2 + s3 • unit n g.2 + s2 • unit n f2.2 = 0 := by
      rw [← h2, ← h3, one_smul]; abel
    exact three_units_ne_zero hn _ _ _ 1 s3 s2 (Or.inl rfl) hs3 hs2 h0

/-- The electric level of a nonzero gauge-invariant label: if every link of its support carries at
least `ε₂ ≥ 0`, the level `Σ_e ε_{2j_e+1}` is at least `4 ε₂` (the bound `m₁^el ≥ g_s ε` of
Theorem `cl:thm:electric`, with `g_s = 4`). -/
theorem electric_level_lower [∀ i, NeZero (n i)] (hn : ∀ i, 4 ≤ n i)
    (F : Finset (Site n × Fin 3)) (hF : F.Nonempty) (hdeg : ∀ v, (F.filter (Meets v)).card ≠ 1)
    (ε : Site n × Fin 3 → ℝ) (ε₂ : ℝ) (h0 : 0 ≤ ε₂) (hε : ∀ f ∈ F, ε₂ ≤ ε f) :
    4 * ε₂ ≤ ∑ f ∈ F, ε f := by
  have h4 := gauss_support_card hn F hF hdeg
  have := Finset.card_nsmul_le_sum F ε ε₂ hε
  rw [nsmul_eq_mul] at this
  have h4' : (4 : ℝ) ≤ F.card := by exact_mod_cast h4
  nlinarith

end YangMills.Bhattacharjee.Electric
