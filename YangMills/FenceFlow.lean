import Mathlib

/-!
# Bhattacharjee's fence flow, Euler's formula with a fence, and the arithmetic of Appendix S

This file formalizes the parts of Appendix S of the paper ("Bhattacharjee's constructions toward
the first strip") that are statements about finite sets and real numbers.

* **Bhattacharjee's fence flow** (Lemma S.5). A support is a finite set `γ` of plaquettes; for a
  link `l` the plaquettes of `γ` at `l` form a finite set `A l`. For a block `B` with
  `C0 ⊆ B ⊆ γ`, the *fence* `F(B)` is the set of links whose plaquettes meet both `B` and its
  complement, and the *price* of `B` is `α |F(B)| + β |B|`. We prove:
  (i) the fence count, and hence the price, is submodular;
  (ii) the best blocks are closed under intersections and unions, so there is exactly one smallest
  best block, the *block* of the support;
  (iii) the dent rule: adding a plaquette whose four links each carry two plaquettes changes the
  fence by `4 - 2k`, where `k` of those links have their other plaquette in the block;
  (iv) the flow, which adds one price-lowering plaquette at a time, never leaves the block.
  Deep Bhattacharjee took the idea of the fence flow from Perelman's papers: the curve-shortening
  flow in G. Perelman, *Finite extinction time for the solutions to the Ricci flow on certain
  three-manifolds*, arXiv:math/0307245 (2003), and the cutting at necks of the Ricci flow with
  surgery in G. Perelman, *Ricci flow with surgery on three-manifolds*, arXiv:math/0303109 (2003).
* **Euler's formula with a fence** (Lemma S.6). The relation `2V = 2|R| + |F| + 2χ` between the
  vertices, faces, fence and Euler characteristic of the outside of a block, from the face count
  `4|R| = 2E_int + |F|`, the edge count `E = E_int + |F|` and Euler's formula; and the fee per fence
  link, `(100/83)^(1/2) < 1.0977`. The construction of the surface with boundary is in the paper.
* **The constants** of Lemma S.3 (`e^(3/200) - 1 < 0.0151131`), of the perforated grid
  (Lemma S.4: the weight per plaquette between the meeting points and the weights of a straight
  section), of the fence-flow examples, and `β < 2α` for the price of Appendix S.
-/

namespace YangMills.FenceFlow

open Finset

variable {P L : Type*} [DecidableEq P] [Fintype L]

/-- The fence of a block `B`: the links `l` whose plaquettes `A l` meet `B` and are not all in `B`. -/
def fence (A : L → Finset P) (B : Finset P) : Finset L :=
  univ.filter fun l => (A l ∩ B).Nonempty ∧ ¬ A l ⊆ B

/-- The contribution of one link to the fence counts is submodular. -/
theorem fence_ind_submod (a B B' : Finset P) :
    ((if (a ∩ (B ∪ B')).Nonempty ∧ ¬ a ⊆ B ∪ B' then 1 else 0) +
        (if (a ∩ (B ∩ B')).Nonempty ∧ ¬ a ⊆ B ∩ B' then 1 else 0) : ℕ) ≤
      (if (a ∩ B).Nonempty ∧ ¬ a ⊆ B then 1 else 0) +
        (if (a ∩ B').Nonempty ∧ ¬ a ⊆ B' then 1 else 0) := by
  have hNu : (a ∩ (B ∪ B')).Nonempty → (a ∩ B).Nonempty ∨ (a ∩ B').Nonempty := by
    rintro ⟨x, hx⟩
    rw [mem_inter, mem_union] at hx
    rcases hx with ⟨ha, hb | hb⟩
    · exact Or.inl ⟨x, mem_inter.2 ⟨ha, hb⟩⟩
    · exact Or.inr ⟨x, mem_inter.2 ⟨ha, hb⟩⟩
  have hNi : (a ∩ (B ∩ B')).Nonempty → (a ∩ B).Nonempty ∧ (a ∩ B').Nonempty := by
    rintro ⟨x, hx⟩
    rw [mem_inter, mem_inter] at hx
    exact ⟨⟨x, mem_inter.2 ⟨hx.1, hx.2.1⟩⟩, ⟨x, mem_inter.2 ⟨hx.1, hx.2.2⟩⟩⟩
  have hCu1 : a ⊆ B → a ⊆ B ∪ B' := fun h _ hx => mem_union_left _ (h hx)
  have hCu2 : a ⊆ B' → a ⊆ B ∪ B' := fun h _ hx => mem_union_right _ (h hx)
  have hCi : a ⊆ B ∩ B' ↔ a ⊆ B ∧ a ⊆ B' := subset_inter_iff
  have key1 : (a ∩ (B ∩ B')).Nonempty ∧ ¬ a ⊆ B ∩ B' →
      ((a ∩ B).Nonempty ∧ ¬ a ⊆ B) ∨ ((a ∩ B').Nonempty ∧ ¬ a ⊆ B') := by
    rintro ⟨hn, hc⟩
    obtain ⟨n1, n2⟩ := hNi hn
    by_cases h1 : a ⊆ B
    · exact Or.inr ⟨n2, fun h2 => hc (hCi.2 ⟨h1, h2⟩)⟩
    · exact Or.inl ⟨n1, h1⟩
  have key2 : (a ∩ (B ∪ B')).Nonempty ∧ ¬ a ⊆ B ∪ B' →
      ((a ∩ B).Nonempty ∧ ¬ a ⊆ B) ∨ ((a ∩ B').Nonempty ∧ ¬ a ⊆ B') := by
    rintro ⟨hn, hc⟩
    rcases hNu hn with n1 | n2
    · exact Or.inl ⟨n1, fun h => hc (hCu1 h)⟩
    · exact Or.inr ⟨n2, fun h => hc (hCu2 h)⟩
  have key3 : (a ∩ (B ∪ B')).Nonempty ∧ ¬ a ⊆ B ∪ B' →
      (a ∩ (B ∩ B')).Nonempty ∧ ¬ a ⊆ B ∩ B' →
      ((a ∩ B).Nonempty ∧ ¬ a ⊆ B) ∧ ((a ∩ B').Nonempty ∧ ¬ a ⊆ B') := by
    rintro ⟨-, hc⟩ ⟨hn, -⟩
    obtain ⟨n1, n2⟩ := hNi hn
    exact ⟨⟨n1, fun h => hc (hCu1 h)⟩, ⟨n2, fun h => hc (hCu2 h)⟩⟩
  by_cases hu : (a ∩ (B ∪ B')).Nonempty ∧ ¬ a ⊆ B ∪ B'
  · by_cases hi : (a ∩ (B ∩ B')).Nonempty ∧ ¬ a ⊆ B ∩ B'
    · obtain ⟨hb, hb'⟩ := key3 hu hi
      rw [if_pos hu, if_pos hi, if_pos hb, if_pos hb']
    · rw [if_pos hu, if_neg hi]
      rcases key2 hu with hb | hb'
      · rw [if_pos hb]
        split_ifs <;> omega
      · rw [if_pos hb']
        split_ifs <;> omega
  · rw [if_neg hu]
    by_cases hi : (a ∩ (B ∩ B')).Nonempty ∧ ¬ a ⊆ B ∩ B'
    · rw [if_pos hi]
      rcases key1 hi with hb | hb'
      · rw [if_pos hb]
        split_ifs <;> omega
      · rw [if_pos hb']
        split_ifs <;> omega
    · rw [if_neg hi]
      split_ifs <;> omega

/-- Lemma S.5(i) for the fence: `|F(B ∪ B')| + |F(B ∩ B')| ≤ |F(B)| + |F(B')|`. -/
theorem fence_submodular (A : L → Finset P) (B B' : Finset P) :
    (fence A (B ∪ B')).card + (fence A (B ∩ B')).card ≤ (fence A B).card + (fence A B').card := by
  simp only [fence, card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun l _ => fence_ind_submod (A l) B B'

/-- The price of a block: `α` per fence link and `β` per plaquette weighed exactly. -/
noncomputable def price (α β : ℝ) (A : L → Finset P) (B : Finset P) : ℝ :=
  α * (fence A B).card + β * B.card

/-- Lemma S.5(i): the price is submodular. -/
theorem price_submodular {α β : ℝ} (hα : 0 ≤ α) (A : L → Finset P) (B B' : Finset P) :
    price α β A (B ∪ B') + price α β A (B ∩ B') ≤ price α β A B + price α β A B' := by
  unfold price
  have h1 : ((fence A (B ∪ B')).card : ℝ) + (fence A (B ∩ B')).card ≤
      (fence A B).card + (fence A B').card := by
    exact_mod_cast fence_submodular A B B'
  have h2 : ((B ∪ B').card : ℝ) + (B ∩ B').card = B.card + B'.card := by
    exact_mod_cast card_union_add_card_inter B B'
  have h3 : β * ((B ∪ B').card : ℝ) + β * (B ∩ B').card = β * B.card + β * B'.card := by
    rw [← mul_add, ← mul_add, h2]
  have h4 := mul_le_mul_of_nonneg_left h1 hα
  rw [mul_add, mul_add] at h4
  linarith

/-- `B` is a best block between `C0` and `γ`: no block between them has a smaller price. -/
def IsBest (α β : ℝ) (A : L → Finset P) (C0 γ B : Finset P) : Prop :=
  C0 ⊆ B ∧ B ⊆ γ ∧ ∀ T, C0 ⊆ T → T ⊆ γ → price α β A B ≤ price α β A T

/-- Lemma S.5(ii): the best blocks are closed under intersections. -/
theorem best_inter {α β : ℝ} (hα : 0 ≤ α) {A : L → Finset P} {C0 γ B B' : Finset P}
    (hB : IsBest α β A C0 γ B) (hB' : IsBest α β A C0 γ B') : IsBest α β A C0 γ (B ∩ B') := by
  obtain ⟨h0, h1, h2⟩ := hB
  obtain ⟨h0', h1', h2'⟩ := hB'
  refine ⟨subset_inter h0 h0', fun x hx => h1 (mem_inter.1 hx).1, fun T hT hTγ => ?_⟩
  have hs := price_submodular (β := β) hα A B B'
  have hu := h2 (B ∪ B') (fun x hx => mem_union_left _ (h0 hx)) (union_subset h1 h1')
  have hT' := h2' T hT hTγ
  linarith

/-- Lemma S.5(ii): the best blocks are closed under unions. -/
theorem best_union {α β : ℝ} (hα : 0 ≤ α) {A : L → Finset P} {C0 γ B B' : Finset P}
    (hB : IsBest α β A C0 γ B) (hB' : IsBest α β A C0 γ B') : IsBest α β A C0 γ (B ∪ B') := by
  obtain ⟨h0, h1, h2⟩ := hB
  obtain ⟨h0', h1', h2'⟩ := hB'
  refine ⟨fun x hx => mem_union_left _ (h0 hx), union_subset h1 h1', fun T hT hTγ => ?_⟩
  have hs := price_submodular (β := β) hα A B B'
  have hi := h2 (B ∩ B') (subset_inter h0 h0') (fun x hx => h1 (mem_inter.1 hx).1)
  have hT' := h2' T hT hTγ
  linarith

/-- Lemma S.5(ii): every support has exactly one smallest best block, its *block*: a best block
contained in every best block. -/
theorem exists_block {α β : ℝ} (hα : 0 ≤ α) (A : L → Finset P) {C0 γ : Finset P} (h : C0 ⊆ γ) :
    ∃ Bs, IsBest α β A C0 γ Bs ∧ ∀ B, IsBest α β A C0 γ B → Bs ⊆ B := by
  classical
  set I := γ.powerset.filter (fun S => C0 ⊆ S) with hI
  have memI : ∀ T, C0 ⊆ T → T ⊆ γ → T ∈ I := fun T h1 h2 =>
    mem_filter.2 ⟨mem_powerset.2 h2, h1⟩
  have hIne : I.Nonempty := ⟨γ, memI γ h (subset_refl _)⟩
  obtain ⟨S0, hS0, hmin⟩ := I.exists_min_image (price α β A) hIne
  have hS0best : IsBest α β A C0 γ S0 :=
    ⟨(mem_filter.1 hS0).2, mem_powerset.1 (mem_filter.1 hS0).1,
      fun T h1 h2 => hmin T (memI T h1 h2)⟩
  set M := I.filter (fun S => IsBest α β A C0 γ S) with hM
  have hMne : M.Nonempty := ⟨S0, mem_filter.2 ⟨hS0, hS0best⟩⟩
  refine ⟨M.inf' hMne id, ?_, fun B hB => ?_⟩
  · exact inf'_mem {S : Finset P | IsBest α β A C0 γ S}
      (fun x hx y hy => by simpa only [inf_eq_inter, Set.mem_setOf_eq] using best_inter hα hx hy)
      M hMne id (fun b hb => (mem_filter.1 hb).2)
  · exact inf'_le id (mem_filter.2 ⟨memI B hB.1 hB.2.1, hB⟩)

/-- Lemma S.5(iii), the dent rule. Let `p ∉ B`, let `Lp` be the links of `p`, each carrying exactly
the two plaquettes `p` and `q l ≠ p`, and suppose `p` lies at no other link. Then adding `p` to `B`
removes from the fence the `k` links of `p` whose other plaquette lies in `B` and adds the others:
`|F(B ∪ {p})| + 2k = |F(B)| + |Lp|`. -/
theorem dent_rule [DecidableEq L] (A : L → Finset P) (B : Finset P) (p : P) (hp : p ∉ B) (Lp : Finset L)
    (q : L → P) (hA : ∀ l ∈ Lp, A l = {p, q l}) (hq : ∀ l ∈ Lp, q l ≠ p)
    (hout : ∀ l, l ∉ Lp → p ∉ A l) :
    (fence A (insert p B)).card + 2 * (univ.filter fun l => l ∈ Lp ∧ q l ∈ B).card =
      (fence A B).card + (univ.filter fun l => l ∈ Lp).card := by
  simp only [fence, card_filter]
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : l ∈ Lp
  · have hql := hq l hl
    rw [hA l hl]
    by_cases hqB : q l ∈ B
    · have e1 : ¬ ((({p, q l} : Finset P) ∩ insert p B).Nonempty ∧
          ¬ ({p, q l} : Finset P) ⊆ insert p B) := by
        rintro ⟨-, h⟩
        apply h
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem hqB
      have e2 : (({p, q l} : Finset P) ∩ B).Nonempty ∧ ¬ ({p, q l} : Finset P) ⊆ B :=
        ⟨⟨q l, mem_inter.2 ⟨mem_insert_of_mem (mem_singleton_self _), hqB⟩⟩,
          fun h => hp (h (mem_insert_self _ _))⟩
      rw [if_neg e1, if_pos e2, if_pos (⟨hl, hqB⟩ : l ∈ Lp ∧ q l ∈ B), if_pos hl] <;> norm_num
    · have e3 : (({p, q l} : Finset P) ∩ insert p B).Nonempty ∧
          ¬ ({p, q l} : Finset P) ⊆ insert p B := by
        refine ⟨⟨p, mem_inter.2 ⟨mem_insert_self _ _, mem_insert_self _ _⟩⟩, fun h => ?_⟩
        have hm := h (mem_insert_of_mem (mem_singleton_self (q l)))
        rw [mem_insert] at hm
        rcases hm with h' | h'
        · exact hql h'
        · exact hqB h'
      have e4 : ¬ ((({p, q l} : Finset P) ∩ B).Nonempty ∧ ¬ ({p, q l} : Finset P) ⊆ B) := by
        rintro ⟨⟨x, hx⟩, -⟩
        rw [mem_inter, mem_insert, mem_singleton] at hx
        rcases hx with ⟨rfl | rfl, hxB⟩
        · exact hp hxB
        · exact hqB hxB
      rw [if_pos e3, if_neg (fun h : l ∈ Lp ∧ q l ∈ B => hqB h.2), if_neg e4, if_pos hl] <;> norm_num
  · have hpl := hout l hl
    have hN : (A l ∩ insert p B).Nonempty ↔ (A l ∩ B).Nonempty := by
      constructor
      · rintro ⟨x, hx⟩
        rw [mem_inter, mem_insert] at hx
        rcases hx with ⟨ha, rfl | hb⟩
        · exact absurd ha hpl
        · exact ⟨x, mem_inter.2 ⟨ha, hb⟩⟩
      · rintro ⟨x, hx⟩
        rw [mem_inter] at hx
        exact ⟨x, mem_inter.2 ⟨hx.1, mem_insert_of_mem hx.2⟩⟩
    have hS : A l ⊆ insert p B ↔ A l ⊆ B := by
      constructor
      · intro h x hx
        have hm := h hx
        rw [mem_insert] at hm
        rcases hm with rfl | h'
        · exact absurd hx hpl
        · exact h'
      · intro h
        exact h.trans (subset_insert _ _)
    have hc := and_congr hN (not_congr hS)
    rw [if_neg (fun h : l ∈ Lp ∧ q l ∈ B => hl h.1), if_neg hl]
    by_cases hc2 : (A l ∩ B).Nonempty ∧ ¬ A l ⊆ B
    · rw [if_pos (hc.2 hc2), if_pos hc2] <;> norm_num
    · rw [if_neg (fun h => hc2 (hc.1 h)), if_neg hc2] <;> norm_num

/-- Lemma S.5(iii) for a plaquette of the lattice, which has four links: the fence changes by
`4 - 2k`. -/
theorem dent_rule_four [DecidableEq L] (A : L → Finset P) (B : Finset P) (p : P) (hp : p ∉ B) (Lp : Finset L)
    (q : L → P) (hA : ∀ l ∈ Lp, A l = {p, q l}) (hq : ∀ l ∈ Lp, q l ≠ p)
    (hout : ∀ l, l ∉ Lp → p ∉ A l) (h4 : (univ.filter fun l => l ∈ Lp).card = 4) :
    ((fence A (insert p B)).card : ℤ) - (fence A B).card =
      4 - 2 * (univ.filter fun l => l ∈ Lp ∧ q l ∈ B).card := by
  have h := dent_rule A B p hp Lp q hA hq hout
  rw [h4] at h
  omega

/-- Lemma S.5(iv): the flow never overshoots. If `B` lies inside a best block `Bs` and adding
`p ∈ γ` to `B` lowers the price, then `p` lies in `Bs`. -/
theorem flow_stays_in_block {α β : ℝ} (hα : 0 ≤ α) (A : L → Finset P) {C0 γ B Bs : Finset P}
    {p : P} (hBs : IsBest α β A C0 γ Bs) (hBBs : B ⊆ Bs) (hpγ : p ∈ γ)
    (hlow : price α β A (insert p B) < price α β A B) : p ∈ Bs := by
  by_contra hp
  have hu : insert p B ∪ Bs = insert p Bs := by
    ext x
    simp only [mem_union, mem_insert]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (hBBs h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
  have hi : insert p B ∩ Bs = B := by
    ext x
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact absurd (h ▸ h') hp
      · exact h
    · intro h
      exact ⟨Or.inr h, hBBs h⟩
  have hs := price_submodular (β := β) hα A (insert p B) Bs
  rw [hu, hi] at hs
  have hmin := hBs.2.2 (insert p Bs) (hBs.1.trans (subset_insert _ _))
    (insert_subset hpγ hBs.2.1)
  linarith

/-- Lemma S.6(ii): `2V = 2|R| + |F| + 2χ`, from `4|R| = 2E_int + |F|`, `E = E_int + |F|` and
Euler's formula `V - E + |R| = χ`. -/
theorem euler_fence (V E Eint R F χ : ℤ) (h4 : 4 * R = 2 * Eint + F) (hE : E = Eint + F)
    (hχ : V - E + R = χ) : 2 * V = 2 * R + F + 2 * χ := by
  omega

/-- Lemma S.6(iv): an exponent bound turns the weighted sum into a count. If `0 < z ≤ 1`,
`V ≤ W` and the outsides weigh `N * (y^m z^V) ≤ A`, then `N * (y^m z^W) ≤ A`. -/
theorem outside_count {N A y z V W : ℝ} {m : ℕ} (hN : 0 ≤ N) (hy : 0 < y) (hz0 : 0 < z)
    (hz1 : z ≤ 1) (hVW : V ≤ W) (hsum : N * (y ^ m * z ^ V) ≤ A) : N * (y ^ m * z ^ W) ≤ A := by
  have hzW : z ^ W ≤ z ^ V := Real.rpow_le_rpow_of_exponent_ge hz0 hz1 hVW
  have hym : 0 ≤ y ^ m := pow_nonneg hy.le m
  calc N * (y ^ m * z ^ W) ≤ N * (y ^ m * z ^ V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzW hym) hN
    _ ≤ A := hsum

/-- The fee per fence link: `(100/83)^(1/2) < 1.0977`. -/
theorem fee_lt : Real.sqrt (100 / 83) < 1.0977 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The price of Appendix S has `β < 2α`: with `2α = log(100/83)` and `β = log(0.7802/0.6572)`,
so the flow fills exactly the dents (plaquettes meeting the block along three or four links). -/
theorem beta_lt_two_alpha : Real.log (0.7802 / 0.6572) < Real.log (100 / 83) :=
  Real.log_lt_log (by norm_num) (by norm_num)

/-- The fence-flow examples: the fee of the stars' fence of `24` links exceeds `9.3`, and that of
the block's fence of `12` links is below `3.1`. -/
theorem fence_examples : (9.3 : ℝ) < (100 / 83) ^ 12 ∧ ((100 : ℝ) / 83) ^ 6 < 3.1 := by
  constructor <;> norm_num

/-- Lemma S.3: under the Fernández–Procacci criterion the target per link moves from
`α/2 = 3/200` to `e^(3/200) - 1 < 0.0151131`, by less than `1.131·10⁻⁴`. -/
theorem fp_target : Real.exp (3 / 200) - 1 < 0.0151131 := by
  have hx : |(3 / 200 : ℝ)| ≤ 1 := by
    rw [abs_of_pos (by norm_num)]
    norm_num
  have h := Real.exp_bound hx (n := 4) (by norm_num)
  have h' := (abs_le.mp h).2
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 200)] at h'
  norm_num [Finset.sum_range_succ, Nat.factorial] at h'
  linarith

/-- Lemma S.4, the weights of the perforated grid: with `y = t'Ψ²/(1 - s)`, `t' = 0.15236`,
`Ψ = 100/99`, `s = 3/800`, the weight per plaquette is below `0.15604`, a straight unit-square
section costs `y⁴ < 5.93·10⁻⁴`, and the exploration charges `(5y)⁴ > 0.370` for it. -/
theorem section_weights :
    (0.15236 * (100 / 99) ^ 2 / (1 - 3 / 800) : ℝ) < 0.15604 ∧
      (0.15236 * (100 / 99) ^ 2 / (1 - 3 / 800) : ℝ) ^ 4 < 5.93e-4 ∧
      (0.370 : ℝ) < (5 * (0.15236 * (100 / 99) ^ 2 / (1 - 3 / 800))) ^ 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end YangMills.FenceFlow
