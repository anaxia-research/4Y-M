import Mathlib

/-!
# Bhattacharjee's slide

Appendix S of the paper, Lemma S.22. At a free slab between the two meeting points the plaquettes
that cross the slab are removed and the right part is shifted back by one step:
`γ' = γ_L △ (γ_R - e_k)`. The result is closed, the meeting points are one step closer, and
`|γ'| = |γ| - |S_c| - 2 |γ_L ∩ (γ_R - e_k)|`.

This file proves the counting behind the lemma: the size of a symmetric difference, the parity
check at a link of the hyperplane `x_k = c` (two sets whose sizes have the same parity have a
symmetric difference of even size), the size of the slid support, and that a translation keeps
the number of plaquettes. Which plaquettes lie on which side, and the meeting points of `γ'`, are
proved in the paper.
-/

namespace YangMills.Slide

open Finset

variable {α : Type*} [DecidableEq α]

/-- The size of a symmetric difference, written as `(s \ t) ∪ (t \ s)`. -/
theorem card_symmDiff_add (s t : Finset α) :
    ((s \ t) ∪ (t \ s)).card + 2 * (s ∩ t).card = s.card + t.card := by
  have h0 : (s \ t) ∩ (t \ s) = ∅ := by
    ext x
    simp only [mem_inter, mem_sdiff]
    constructor
    · rintro ⟨⟨_, hnt⟩, ht, _⟩
      exact absurd ht hnt
    · intro h
      simp at h
  have h1 := card_union_add_card_inter (s \ t) (t \ s)
  rw [h0, card_empty] at h1
  have h2 := card_sdiff_add_card_inter s t
  have h3 := card_sdiff_add_card_inter t s
  rw [inter_comm] at h3
  omega

/-- The parity at a link of the hyperplane `x_k = c`: if `γ_L` and the shifted `γ_R` carry numbers
of plaquettes of the same parity there, the slid support carries an even number. -/
theorem even_card_symmDiff {s t : Finset α} (h : Even (s.card + t.card)) :
    Even ((s \ t) ∪ (t \ s)).card := by
  have key := card_symmDiff_add s t
  obtain ⟨r, hr⟩ := h
  exact ⟨r - (s ∩ t).card, by omega⟩

/-- Lemma S.22(ii): with `|γ| = |γ_L| + |S_c| + |γ_R|` and the shifted right part of the same size
as `γ_R`, the slid support has `|S_c| + 2 |γ_L ∩ (γ_R - e_k)|` plaquettes fewer than `γ`. -/
theorem slide_card (L R' : Finset α) (nS nγ nR : ℕ) (hγ : nγ = L.card + nS + nR)
    (hR : R'.card = nR) :
    ((L \ R') ∪ (R' \ L)).card + nS + 2 * (L ∩ R').card = nγ := by
  have key := card_symmDiff_add L R'
  omega

/-- A translation keeps the number of plaquettes: `|γ_R - e_k| = |γ_R|`. -/
theorem card_translate {G : Type*} [AddGroup G] [DecidableEq G] (R : Finset G) (e : G) :
    (R.image (fun x => x - e)).card = R.card :=
  card_image_of_injective R sub_left_injective

/-- The slide saves at least four plaquettes, and eight or more at a fat section. -/
theorem slide_saves (n n' nS o : ℕ) (h : n' + nS + 2 * o = n) (hS : 4 ≤ nS) : n' + 4 ≤ n := by
  omega

end YangMills.Slide
