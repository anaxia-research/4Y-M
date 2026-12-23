import Mathlib
import YangMills.StrongCoupling.StarThreshold

/-!
# Star responses up to `β_W = 109/300`: the five-neighbour variance and the source margin

The real-number part of the extension of the star response to `|β_W| ≤ β₃ = 109/300`: the
second form `V₃` of the five-neighbour variance bound, the source factor
`θ₃ = 1 - 2g β_W² V₃(|β_W|)` with `g = 3/40`, and the margin `6 θ₃ c s(c) ≤ 1 - 10⁻³` of the
third form of the sources, with `c = |β_W|/4` and `6 c s(c) = λ(c)` of Lemma `lem:sclosed`
(`StarThreshold.lam`). With

  `M(b) = (633/50) b²`, `m(b) = 1/(3/2 + √(M(b) + 25/4))`, `Y(b) = √((1 - (7/4) m(b))(1 - m(b)))`,
  `V₃(b) = (15 m(b))² / (15 - 15 m(b) + (5/4) M(b) + 16 b Y(b))`,

this module checks:

* `V3_zero`, `V3_anti`, `V3_beta3`, `V3_range` (Lemma `lem:V3`): `V₃(0) = 5/4`, `V₃` is
  nonincreasing on `[0, ∞)`, and `V₃(109/300) ≥ 0.689096`, from the rational bounds
  `√(M(β₃) + 25/4) ≤ 2.814473427` and `Y ≤ 0.675738361`;
* `sources_margin` (Theorem `thm:sources3`(b)): `θ₃(b) λ(b/4) ≤ 1 - 10⁻³` for every
  `0 ≤ b ≤ 109/300`, with one split at `b = 0.3606`;
* `theta3_ge`, `c_le_gamma` (Theorem `thm:sources3`(c)): `θ₃ ≥ 0.975` and
  `c ≤ γ''' = θ₃ c s(c)` on the same range;
* `half_of_large_109`, `gap_constant_109`, `datum_constants` (Theorem `thm:downstream`): the
  constants `A < 4.2725/(1 - λ''')`, `B ≤ 27/(4(1 - λ''')²)`,
  `A/n + B/n² ≤ 0.42725 + 27/400 < 1/2` for `n ≥ 10/(1 - λ''')`, the gap constant
  `> 1.08 · 10⁻⁷`, and `192 β₃ · 3 · (1/6) · 2 = 69.76`;
* `source_barrier` (Proposition `prop:barrier`): `λ(b/4)(1 - (5/16) b²) > 1` for every
  `b ∈ [0.3695, 0.4]`, so no improvement of the source coefficient alone reaches `0.37`;
* `uniform_scaling` (Proposition `prop:scaling`): `6 θ c s(c(1 - r)) = θ λ(c(1 - r))/(1 - r)`,
  and the gains `1 - β⋆/|β_W|` needed at `0.37`, `0.375`, `0.38`.

The variance inequality itself (the coupling argument with the generator of the diffusion) and
the second-moment bound `E κ² ≤ 12.66` are proved in the paper; here they enter only through the
explicit functions above.
-/

namespace YangMills.StarSources

open YangMills.StrongCoupling.StarThreshold

/-- `M(b) = (633/50) b²`, the bound on the second moment of the star fields. -/
noncomputable def Mf (b : ℝ) : ℝ := 633 / 50 * b ^ 2

/-- `m(b) = m_⊥(√M(b)) = 1/(3/2 + √(M(b) + 25/4))`. -/
noncomputable def mf (b : ℝ) : ℝ := 1 / (3 / 2 + Real.sqrt (Mf b + 25 / 4))

/-- `Y(b) = √((1 - (7/4) m(b))(1 - m(b)))`. -/
noncomputable def Yf (b : ℝ) : ℝ := Real.sqrt ((1 - 7 / 4 * mf b) * (1 - mf b))

/-- The denominator `15 - 15 m(b) + (5/4) M(b) + 16 b Y(b)` of `V₃`. -/
noncomputable def Df (b : ℝ) : ℝ := 15 - 15 * mf b + 5 / 4 * Mf b + 16 * b * Yf b

/-- The five-neighbour variance, second form: `V₃(b) = (15 m(b))² / D(b)`. -/
noncomputable def V3 (b : ℝ) : ℝ := (15 * mf b) ^ 2 / Df b

/-- The source factor `θ₃(b) = 1 - 2 g b² V₃(b)`, `g = 3/40`. -/
noncomputable def theta3 (b : ℝ) : ℝ := 1 - 2 * (3 / 40) * b ^ 2 * V3 b

/-! ## The functions `m`, `Y` and `V₃` -/

theorem sqrt_ge (b : ℝ) : 5 / 2 ≤ Real.sqrt (Mf b + 25 / 4) := by
  have h : 0 ≤ Mf b := by unfold Mf; positivity
  rw [Real.le_sqrt (by linarith)]
  all_goals linarith

theorem mf_pos (b : ℝ) : 0 < mf b := by
  unfold mf; have := sqrt_ge b; positivity

theorem mf_le (b : ℝ) : mf b ≤ 1 / 4 := by
  unfold mf
  have := sqrt_ge b
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem Mf_mono {b b' : ℝ} (h0 : 0 ≤ b) (h : b ≤ b') : Mf b ≤ Mf b' := by
  unfold Mf; nlinarith

theorem mf_anti {b b' : ℝ} (h0 : 0 ≤ b) (h : b ≤ b') : mf b' ≤ mf b := by
  unfold mf
  have hs := Real.sqrt_le_sqrt (by linarith [Mf_mono h0 h] : Mf b + 25 / 4 ≤ Mf b' + 25 / 4)
  have := sqrt_ge b
  apply one_div_le_one_div_of_le (by linarith)
  linarith

theorem Yf_nonneg (b : ℝ) : 0 ≤ Yf b := Real.sqrt_nonneg _

theorem Yf_mono {b b' : ℝ} (h0 : 0 ≤ b) (h : b ≤ b') : Yf b ≤ Yf b' := by
  unfold Yf
  apply Real.sqrt_le_sqrt
  have hm := mf_anti h0 h
  have h1 := mf_le b
  have h2 := mf_pos b'
  apply mul_le_mul <;> nlinarith

theorem Df_pos (b : ℝ) (h0 : 0 ≤ b) : 0 < Df b := by
  unfold Df
  have := mf_le b
  have := Yf_nonneg b
  have : 0 ≤ Mf b := by unfold Mf; positivity
  have : 0 ≤ 16 * b * Yf b := by positivity
  linarith

/-- `V₃` is nonincreasing on `[0, ∞)`: `M` increases, so `m` decreases and `Y` increases; the
numerator decreases and the denominator increases. -/
theorem V3_anti {b b' : ℝ} (h0 : 0 ≤ b) (h : b ≤ b') : V3 b' ≤ V3 b := by
  unfold V3
  have hm := mf_anti h0 h
  have hm0 := mf_pos b'
  have hD := Df_pos b h0
  apply div_le_div₀ (by positivity) _ hD
  · unfold Df
    have hY := Yf_mono h0 h
    have hY0 := Yf_nonneg b
    have hM := Mf_mono h0 h
    have : 16 * b * Yf b ≤ 16 * b' * Yf b' := by
      have : b * Yf b ≤ b' * Yf b' := mul_le_mul h hY hY0 (by linarith)
      linarith
    linarith
  · nlinarith

/-- `V₃(0) = 5/4`: at `b = 0`, `m = 1/4` and `V₃ = (15/4)²/(45/4)`. -/
theorem V3_zero : V3 0 = 5 / 4 := by
  have hs : Real.sqrt (Mf 0 + 25 / 4) = 5 / 2 := by
    rw [show Mf 0 + 25 / 4 = (5 / 2) ^ 2 by unfold Mf; norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hm : mf 0 = 1 / 4 := by unfold mf; rw [hs]; norm_num
  unfold V3 Df
  rw [hm]
  unfold Mf
  norm_num

/-- The value at `β₃ = 109/300`: `V₃(109/300) ≥ 0.689096`. With the rational bounds
`s = 2.814473427 ≥ √(M(β₃) + 25/4)`, `m(β₃) ≥ m₋ = 1/(3/2 + s)` and
`Y(β₃) ≤ Y₊ = 0.675738361`, the rational number `(15 m₋)²/(15 - 15 m₋ + (5/4) M(β₃) + 16 β₃ Y₊)` is
a lower bound. -/
theorem V3_beta3 : 689096 / 10 ^ 6 ≤ V3 (109 / 300) := by
  set s : ℝ := 2814473427 / 10 ^ 9 with hs_def
  set mm : ℝ := 1 / (3 / 2 + s) with hmm_def
  set Yp : ℝ := 675738361 / 10 ^ 9 with hYp_def
  have hsq : Real.sqrt (Mf (109 / 300) + 25 / 4) ≤ s := by
    rw [Real.sqrt_le_left (by norm_num)]
    unfold Mf; norm_num [hs_def]
  have hm : mm ≤ mf (109 / 300) := by
    unfold mf
    apply one_div_le_one_div_of_le (by linarith [sqrt_ge (109 / 300)])
    linarith
  have hm1 := mf_le (109 / 300)
  have hmm0 : 0 < mm := by rw [hmm_def]; positivity
  have hY : Yf (109 / 300) ≤ Yp := by
    unfold Yf
    calc Real.sqrt ((1 - 7 / 4 * mf (109 / 300)) * (1 - mf (109 / 300)))
        ≤ Real.sqrt ((1 - 7 / 4 * mm) * (1 - mm)) := by
          apply Real.sqrt_le_sqrt
          apply mul_le_mul <;> nlinarith
      _ ≤ Yp := by
          rw [Real.sqrt_le_left (by norm_num)]
          rw [hmm_def, hs_def, hYp_def]; norm_num
  have hD : Df (109 / 300) ≤ 15 - 15 * mm + 5 / 4 * Mf (109 / 300) + 16 * (109 / 300) * Yp := by
    unfold Df; nlinarith
  have hDpos := Df_pos (109 / 300) (by norm_num)
  unfold V3
  calc (689096 / 10 ^ 6 : ℝ)
      ≤ (15 * mm) ^ 2 / (15 - 15 * mm + 5 / 4 * Mf (109 / 300) + 16 * (109 / 300) * Yp) := by
        rw [hmm_def, hs_def, hYp_def]; unfold Mf; norm_num
    _ ≤ (15 * mf (109 / 300)) ^ 2 / Df (109 / 300) := by
        apply div_le_div₀ (by positivity) _ hDpos hD
        nlinarith

/-- On `0 ≤ b ≤ 109/300`: `0.689096 ≤ V₃(b) ≤ 5/4`. -/
theorem V3_range (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 109 / 300) :
    689096 / 10 ^ 6 ≤ V3 b ∧ V3 b ≤ 5 / 4 :=
  ⟨V3_beta3.trans (V3_anti h0 h1), V3_zero ▸ V3_anti le_rfl h0⟩

/-! ## The margin of the third form of the sources -/

/-- `λ(c) = 6 c s(c)` is nondecreasing on `[0, 1/6]`. -/
theorem lam_mono {c c' : ℝ} (h0 : 0 ≤ c) (hc : c ≤ c') (h1 : c' ≤ 1 / 6) : lam c ≤ lam c' := by
  have hs := s_mono h0 hc h1
  have hs0 : 0 ≤ s c := by
    rw [s_closed c h0 (hc.trans h1)]; have := den_ge c h0 (hc.trans h1); positivity
  unfold lam
  exact mul_le_mul (by linarith) hs hs0 (by linarith)

/-- `λ(0.3606/4) ≤ 0.99835` and `λ(β₃/4) ≤ 1.0125037`, in the closed form
`λ = 6c(1 + c)/(1 - 4c - 6c²)`. -/
theorem lam_values : lam (3606 / 40000) ≤ 99835 / 100000 ∧ lam (109 / 1200) ≤ 10125037 / 10 ^ 7 := by
  constructor
  · unfold lam; rw [s_closed _ (by norm_num) (by norm_num)]; unfold den; norm_num
  · unfold lam; rw [s_closed _ (by norm_num) (by norm_num)]; unfold den; norm_num

/-- The third form of the sources, part (b): for `0 ≤ b = |β_W| ≤ 109/300`,
`6 θ₃ c s(c) = θ₃(b) λ(b/4) ≤ 1 - 10⁻³`. On `[0, 0.3606]` use `θ₃ ≤ 1` and
`λ ≤ λ(0.3606/4) ≤ 0.99835`; on `[0.3606, 109/300]` use `V₃ ≥ 0.689096`, so
`θ₃ ≤ 1 - 2g (0.3606)² · 0.689096`, and `λ ≤ λ(β₃/4)`. -/
theorem sources_margin (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 109 / 300) :
    theta3 b * lam (b / 4) ≤ 1 - 1 / 1000 := by
  obtain ⟨hV, hV'⟩ := V3_range b h0 h1
  have hl0 : 0 ≤ lam (b / 4) := lam_nonneg _ (by linarith) (by linarith)
  obtain ⟨hlo, hhi⟩ := lam_values
  rcases le_total b (3606 / 10000) with hb | hb
  · have hθ : theta3 b ≤ 1 := by unfold theta3; nlinarith [sq_nonneg b]
    have hl : lam (b / 4) ≤ lam (3606 / 40000) := lam_mono (by linarith) (by linarith) (by norm_num)
    nlinarith
  · have hθ : theta3 b ≤ 1 - 2 * (3 / 40) * (3606 / 10000) ^ 2 * (689096 / 10 ^ 6) := by
      unfold theta3
      have : (3606 / 10000 : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith
      have : (3606 / 10000 : ℝ) ^ 2 * (689096 / 10 ^ 6) ≤ b ^ 2 * V3 b :=
        mul_le_mul this hV (by norm_num) (by positivity)
      linarith
    have hl : lam (b / 4) ≤ lam (109 / 1200) := lam_mono (by linarith) (by linarith) (by norm_num)
    calc theta3 b * lam (b / 4)
        ≤ (1 - 2 * (3 / 40) * (3606 / 10000) ^ 2 * (689096 / 10 ^ 6)) * lam (b / 4) :=
          mul_le_mul_of_nonneg_right hθ hl0
      _ ≤ (1 - 2 * (3 / 40) * (3606 / 10000) ^ 2 * (689096 / 10 ^ 6)) * (10125037 / 10 ^ 7) :=
          mul_le_mul_of_nonneg_left (hl.trans hhi) (by norm_num)
      _ ≤ 1 - 1 / 1000 := by norm_num

/-- Part (c): `θ₃ ≥ 1 - (5/2) g β₃² ≥ 0.975` on `0 ≤ b ≤ 109/300`. -/
theorem theta3_ge (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 109 / 300) : 975 / 1000 ≤ theta3 b := by
  obtain ⟨-, hV'⟩ := V3_range b h0 h1
  have hb2 : b ^ 2 ≤ (109 / 300) ^ 2 := by nlinarith
  have : b ^ 2 * V3 b ≤ (109 / 300) ^ 2 * (5 / 4) :=
    mul_le_mul hb2 hV' (by linarith [V3_range b h0 h1]) (by positivity)
  unfold theta3
  nlinarith

/-- Part (c): `c ≤ γ''' = θ₃ c s(c)`, because `θ₃ ≥ 1 - 40 g c²` (as `V₃ ≤ 5/4`),
`s(c) ≥ 1 + 5c` and `(1 - 3c²)(1 + 5c) ≥ 1`. -/
theorem c_le_gamma (b : ℝ) (h0 : 0 ≤ b) (h1 : b ≤ 109 / 300) :
    b / 4 ≤ theta3 b * (b / 4) * s (b / 4) := by
  obtain ⟨-, hV'⟩ := V3_range b h0 h1
  set c := b / 4 with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 109 / 1200 := by rw [hc]; linarith
  have hθ : 1 - 3 * c ^ 2 ≤ theta3 b := by
    unfold theta3
    have : b ^ 2 * V3 b ≤ b ^ 2 * (5 / 4) := mul_le_mul_of_nonneg_left hV' (by positivity)
    have hb : b = 4 * c := by rw [hc]; ring
    rw [hb] at this ⊢
    nlinarith
  have hden := den_ge c hc0 (by linarith)
  have hs : 1 + 5 * c ≤ s c := by
    rw [s_closed c hc0 (by linarith), le_div_iff₀ (by linarith)]
    unfold den
    nlinarith [sq_nonneg c, mul_nonneg hc0 (sq_nonneg c)]
  have h3 : 1 ≤ (1 - 3 * c ^ 2) * (1 + 5 * c) := by nlinarith [sq_nonneg c]
  have h4 : 1 ≤ theta3 b * s c := by
    have : (1 - 3 * c ^ 2) * (1 + 5 * c) ≤ theta3 b * s c :=
      mul_le_mul hθ hs (by linarith) (by linarith [theta3_ge b h0 h1])
    linarith
  nlinarith

/-! ## The constants of the downstream statements -/

/-- The downstream constants with `λ''' ≤ 1 - 10⁻³` and `c ≤ 109/1200`:
`(1 - λ''') A = 1 + 3c + 3λ''' < 4.2725`, `(1 - λ''')² B = (1 - λ''')(6 + 12λ''') ≤ 27/4`, and for
`n ≥ 10/(1 - λ''')`, `A/n + B/n² ≤ 0.42725 + 27/400 = 0.49475 < 1/2`. -/
theorem half_of_large_109 (c l n : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 109 / 1200) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1 - 1 / 1000) (hn : 10 / (1 - l) ≤ n) :
    (1 + 3 * c + 3 * l) / (1 - l) < 4.2725 / (1 - l) ∧
      6 + 18 * l / (1 - l) ≤ 27 / (4 * (1 - l) ^ 2) ∧
      (1 + 3 * c + 3 * l) / (1 - l) / n + (6 + 18 * l / (1 - l)) / n ^ 2 ≤ 0.42725 + 27 / 400 ∧
      (0.42725 : ℝ) + 27 / 400 < 1 / 2 := by
  have hp : 0 < 1 - l := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hA : (1 + 3 * c + 3 * l) / (1 - l) < 4.2725 / (1 - l) := by
    rw [div_lt_div_iff_of_pos_right hp]; nlinarith
  have hB : 6 + 18 * l / (1 - l) ≤ 27 / (4 * (1 - l) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : (6 + 18 * l / (1 - l)) * (4 * (1 - l) ^ 2) = 4 * ((1 - l) * (6 + 12 * l)) := by
      field_simp; ring
    rw [this]
    nlinarith [sq_nonneg (l - 1 / 4)]
  have hinv : 1 / n ≤ (1 - l) / 10 := by
    rw [div_le_iff₀ hn0]; rw [div_le_iff₀ hp] at hn; nlinarith
  have hA' : (1 + 3 * c + 3 * l) / (1 - l) / n ≤ 0.42725 := by
    have hA0 : 0 ≤ (1 + 3 * c + 3 * l) / (1 - l) := by apply div_nonneg <;> linarith
    calc (1 + 3 * c + 3 * l) / (1 - l) / n = (1 + 3 * c + 3 * l) / (1 - l) * (1 / n) := by ring
      _ ≤ (4.2725 / (1 - l)) * ((1 - l) / 10) :=
          mul_le_mul hA.le hinv (by positivity) (by positivity)
      _ = 0.42725 := by field_simp; norm_num
  have hB' : (6 + 18 * l / (1 - l)) / n ^ 2 ≤ 27 / 400 := by
    have hB0 : 0 ≤ 6 + 18 * l / (1 - l) := by
      have := div_nonneg (by linarith : (0 : ℝ) ≤ 18 * l) hp.le; linarith
    calc (6 + 18 * l / (1 - l)) / n ^ 2 = (6 + 18 * l / (1 - l)) * (1 / n) ^ 2 := by ring
      _ ≤ (27 / (4 * (1 - l) ^ 2)) * ((1 - l) / 10) ^ 2 :=
          mul_le_mul hB (pow_le_pow_left₀ (by positivity) hinv 2) (by positivity) (by positivity)
      _ = 27 / 400 := by field_simp; norm_num
  exact ⟨hA, hB, by linarith, by norm_num⟩

/-- The gap constant: if `1 - λ''' ≥ 10⁻³` then `(1 - λ''')/(1250 e²) > 1.08 · 10⁻⁷`, since
`e² < 7.39`. -/
theorem gap_constant_109 (l : ℝ) (hl : 1 / 1000 ≤ 1 - l) :
    108 / 10 ^ 9 < (1 - l) / (1250 * Real.exp 2) := by
  have he : Real.exp 2 < 7.39 := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hpos := Real.exp_pos 2
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- The datum constant at `β₃`: `192 · (109/300) · 3 · (1/6) · 2 = 69.76` (it was `69.312` at
`0.361`) and `24 · 69.76 = 1674.24`. -/
theorem datum_constants :
    (192 : ℚ) * (109 / 300) * 3 * (1 / 6) * 2 = 1744 / 25 ∧ (1744 : ℚ) / 25 = 69.76 ∧
      (24 : ℚ) * 69.76 = 1674.24 := by
  norm_num

/-! ## The source-only barrier and the uniform scaling -/

theorem barrier_cell (lo hi b : ℝ) (h0 : 0 ≤ lo) (hlo : lo ≤ b) (hhi : b ≤ hi) (h4 : hi ≤ 2 / 5)
    (hpos : 0 < 1 - 5 / 16 * hi ^ 2) (hval : 1 < lam (lo / 4) * (1 - 5 / 16 * hi ^ 2)) :
    1 < lam (b / 4) * (1 - 5 / 16 * b ^ 2) := by
  have hl := lam_mono (c := lo / 4) (c' := b / 4) (by linarith) (by linarith) (by linarith)
  have hl0 : 0 ≤ lam (lo / 4) := lam_nonneg _ (by linarith) (by linarith)
  have hf : 1 - 5 / 16 * hi ^ 2 ≤ 1 - 5 / 16 * b ^ 2 := by nlinarith
  calc 1 < lam (lo / 4) * (1 - 5 / 16 * hi ^ 2) := hval
    _ ≤ lam (b / 4) * (1 - 5 / 16 * b ^ 2) := mul_le_mul hl hf hpos.le (hl0.trans hl)

/-- The source-only barrier: for every `b ∈ [0.3695, 0.4]`, `λ(b/4)(1 - (5/16) b²) > 1`. With the
forced constants `g ≤ 1/8` and `V ≤ 5/4`, a source factor `θ ≥ 1 - (5/16) β_W²` with the
propagation coefficients kept at `c` gives `6 θ c s(c) > 1` there. Six cells, on each of which
`λ` is bounded below at the left end and the factor at the right end. -/
theorem source_barrier (b : ℝ) (h0 : 3695 / 10000 ≤ b) (h1 : b ≤ 4 / 10) :
    1 < lam (b / 4) * (1 - 5 / 16 * b ^ 2) := by
  have key : ∀ lo hi : ℝ, 0 ≤ lo → hi ≤ 2 / 5 → 0 < 1 - 5 / 16 * hi ^ 2 →
      1 < 6 * (lo / 4) * ((1 + lo / 4) / (1 - 4 * (lo / 4) - 6 * (lo / 4) ^ 2)) *
        (1 - 5 / 16 * hi ^ 2) → lo ≤ b → b ≤ hi → 1 < lam (b / 4) * (1 - 5 / 16 * b ^ 2) := by
    intro lo hi hlo0 hhi hpos hv hlo hbhi
    apply barrier_cell lo hi b hlo0 hlo hbhi hhi hpos
    unfold lam; rw [s_closed _ (by linarith) (by linarith)]; unfold den; exact hv
  rcases le_total b (37 / 100) with b1 | b1
  · exact key (3695 / 10000) (37 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 b1
  rcases le_total b (371 / 1000) with b2 | b2
  · exact key (37 / 100) (371 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) b1 b2
  rcases le_total b (373 / 1000) with b3 | b3
  · exact key (371 / 1000) (373 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) b2 b3
  rcases le_total b (377 / 1000) with b4 | b4
  · exact key (373 / 1000) (377 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) b3 b4
  rcases le_total b (385 / 1000) with b5 | b5
  · exact key (377 / 1000) (385 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) b4 b5
  · exact key (385 / 1000) (4 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) b5 h1

/-- The uniform scaling: with source coefficient `θc` and every propagation coefficient `c(1 - r)`,
`6 θ c s(c(1 - r)) = θ λ(c(1 - r))/(1 - r)`; with `θ = 1 - r` this is `λ(c(1 - r))`, which is `< 1`
iff `|β_W|(1 - r) < β⋆`. The least gains `1 - β⋆/|β_W|` are `0.02454`, `0.03754`, `0.05021` at
`|β_W| = 0.37, 0.375, 0.38`. -/
theorem uniform_scaling (c r θ : ℝ) (hc : 0 < c) (hr : r < 1) :
    6 * θ * c * s (c * (1 - r)) = θ * lam (c * (1 - r)) / (1 - r) ∧
      (0.02453 < 1 - betaStar / 0.37 ∧ 1 - betaStar / 0.37 < 0.02455) ∧
      (0.03753 < 1 - betaStar / 0.375 ∧ 1 - betaStar / 0.375 < 0.03755) ∧
      (0.0502 < 1 - betaStar / 0.38 ∧ 1 - betaStar / 0.38 < 0.05022) := by
  have hr' : (1 - r) ≠ 0 := by linarith
  obtain ⟨h1, h2, -⟩ := beta_star_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lam
    field_simp
  all_goals norm_num
  all_goals constructor <;> linarith

end YangMills.StarSources
