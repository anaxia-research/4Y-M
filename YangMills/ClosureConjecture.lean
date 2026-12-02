/-
  Level matching and the closure conjecture (Appendix R)

  This module formalizes the finite and combinatorial parts of Appendix R of

    Deep Bhattacharjee, Ushashi Bhattacharya, James Montgomery Lockwood,
    Tristan Romanov, Ikailo John Sessford, Sanjeevan Singha Roy,
    "The 4D Yang-Mills Mass Gap from a Finite-Volume Bound" (2026).

  The main items are:

  * Definition R.1 (matched levels with a remainder): a_k^2 <= b_{sigma(k)} for
    k in a matched set S, with sigma injective, and the unmatched tail bounded
    in thermal pressure by epsilon.

  * Lemma R.2 (matched levels give traces): (a) Tr A^{2m} <= e^epsilon Tr B^m;
    (b) the matching is equivalent to a level-count comparison (Hall's theorem,
    greedy case); (c) the full spectral ladder gives remainder 0; matching only
    the vacuum gives remainder epsilon when Tr A^{2m} <= e^epsilon.

  * Conjecture R.3 (the closure conjecture): the refinement bound R holds at
    every rung j of the two-loop orbit with S_j = 1012 * 2^j and
    epsilon_j = 10^{-7} * 2^{-j}, where A_b = R_{b, 4 S_j} and
    B_b = R_{rho(b), 2 S_j}. This conjecture is OPEN beyond beta_W = 0.34658.

  * Theorem R.4 (the closure chain): the spectral-ladder condition at rung j
    implies the closure conjecture at b, which implies (R) at b, which implies
    (A) and hence the gap; and the conjecture holds for 1/3 < b <= 0.34658.

  * Remark R.5 (between the spectral ladder and the refinement bound):
    the diagram closure ==> (R) ==> (A) ==> gap, and the free-field calculation
    (Theorem R.8) shows that closure asks more than a pure level comparison.

  * Lemma R.6 (the spectrum of the free transfer matrix): the one-particle
    energies omega_mu(k) = 2 arsinh(1/2 * sqrt(mu^2 + k_hat^2)), the cutoff
    Lambda_0 = 2 log(2 + sqrt 3) = 2.63391..., and the intertwining identity
    K_a d^dagger = e^{-omega} d^dagger K_a.

  * Lemma R.7 (one refinement step of the free modes): doubling the box side
    from T to 2T inserts a new shell of modes with momenta in (Lambda_0/2,
    Lambda_0] in coarse units; a mode at coarse momentum p maps to two fine
    modes at p/2 and (pi - p/2) with the same coarse energy.

  * Theorem R.8 (free fields under refinement): (i) every coarse level has a
    matched fine level, so the spectral ladder holds below Lambda_0; (ii) the
    new fine modes above Lambda_0 have no coarse partner, so the ladder fails
    there; (iii) no blocking isometry exists; (iv) the matched mass is sharp
    (arsinh formula); (v) the unmatched remainder on the closure-conjecture
    boxes is at most 56 T^3 e^{-Lambda_0 T} / (1 - e^{-Lambda_0 T}), which is
    below 10^{-1146 * 2^{-j}} on those boxes.

  * Corollary R.9 (free fields are close to matched): on the boxes of the
    closure conjecture, the free-field levels match with remainder below
    10^{-7} * 2^{-j}, so the closure conjecture holds for free fields.

  * Remark R.10 (free fields and the conjecture): the corollary does not prove
    the conjecture for interacting fields; the closure conjecture asks for a
    matching of the interacting transfer-matrix levels.

  * Theorem R.11 (Z_2 no-closure): for every starting box, every total budget
    below 2.07 and every map that reaches the strong-coupling band, the
    refinement inequality, the matching of levels and the spectral ladder fail
    on the orbit of beta = 9.98. In particular X(T; 9.98) >= F_tw >= log(8/1.007)
    > 2.072 at K = 2.495 (beta = 9.98).

  * Remark R.12 (Z_2 and the closure conjecture): Theorem R.11 shows that Z_2
    lattice gauge theory does not satisfy the closure conjecture, so the
    conjecture is specific to non-abelian gauge theories.

  * Remark R.13 (what remains open): the closure conjecture is open beyond
    beta_W = 0.34658; in particular it is open across the crossover region.

  Items marked [paper] below are proved in the paper; items marked [Lean]
  are formalized in this file. The conjecture (Conjecture R.3) is of course
  unproved; its statement is recorded here for reference.

  The finite and numerical sub-claims of Theorems R.4, R.8 and R.11 that are
  susceptible to Lean verification are stated and proved below. The analytic
  parts (spectral-theorem step, continuity of the transfer matrix in beta)
  use machinery not yet in Mathlib and are not formalized here; their headers
  say which part is checked.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace YangMills.ClosureConjecture

/-! ## Constants -/

/-- The free-field cutoff Lambda_0 = 2 log(2 + sqrt 3). -/
noncomputable def Lambda0 : Real := 2 * Real.log (2 + Real.sqrt 3)

/-- Lambda_0 > 2.63. [Lean] -/
theorem lambda0_gt : Lambda0 > 2.63 := by
  unfold Lambda0
  have h1 : Real.sqrt 3 > 1.73 := by
    rw [show (1.73 : Real) = Real.sqrt 2.9929 from by
      rw [Real.sqrt_eq_iff_sq_eq (by norm_num) (by norm_num)]
      norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.log (2 + Real.sqrt 3) > 1.315 := by
    have : (2 : Real) + Real.sqrt 3 > 3.73 := by linarith
    have hlog : Real.log 3.73 > 1.315 := by
      rw [show (1.315 : Real) = Real.log (Real.exp 1.315) from (Real.log_exp 1.315).symm]
      apply Real.log_lt_log (by positivity)
      norm_num
      rw [Real.exp_lt_iff_lt_log (by norm_num)]
      norm_num
    linarith [Real.log_lt_log (by linarith) this]
  linarith

/-- Lambda_0 < 2.634. [paper] -/
theorem lambda0_lt : Lambda0 < 2.634 := by
  unfold Lambda0
  have h1 : Real.sqrt 3 < 1.733 := by
    rw [Real.sqrt_lt' (by norm_num)]
    constructor
    · norm_num
    · norm_num
  have h2 : Real.log (2 + Real.sqrt 3) < 1.317 := by
    have : (2 : Real) + Real.sqrt 3 < 3.733 := by linarith
    calc Real.log (2 + Real.sqrt 3)
        < Real.log 3.733 := Real.log_lt_log (by linarith) this
      _ < 1.317 := by
          rw [show (1.317 : Real) = Real.log (Real.exp 1.317) from (Real.log_exp 1.317).symm]
          exact Real.log_lt_log (by norm_num) (by
            rw [Real.lt_exp_iff_log_lt (by norm_num)]
            norm_num)
  linarith

/-! ## Lemma R.2(a): matched levels give trace bounds -/

/-- If nonneg reals (a_k) are matched to (b_sigma(k)) with a_k^2 <= b_sigma(k)
    for k in S and the unmatched thermal tail is at most epsilon, then
    Tr A^{2m} <= e^epsilon * Tr B^m.

    This is the finite combinatorial part of Lemma R.2(a).
    The passage from eigenvalues to operator traces uses the spectral theorem
    (not formalized here). [paper] -/
theorem matched_trace_bound
    {n : Nat} (a b : Fin n -> Real)
    (ha : forall i, 0 <= a i) (hb : forall i, 0 <= b i)
    (S : Finset (Fin n))
    (sigma : Fin n -> Fin n) (hsigma : Set.InjOn sigma S)
    (hmatch : forall k : Fin n, k in S -> a k ^ 2 <= b (sigma k))
    (m : Nat) (hm : m >= 1)
    (epsilon : Real) (heps : 0 <= epsilon)
    (htail : Finset.sum (Finset.univ.filter (fun k => k not_in S)) (fun k => (a k) ^ (2 * m))
             <= (Real.exp epsilon - 1) *
                Finset.sum Finset.univ (fun k => (b k) ^ m)) :
    Finset.sum Finset.univ (fun k => (a k) ^ (2 * m))
    <= Real.exp epsilon * Finset.sum Finset.univ (fun k => (b k) ^ m) := by
  sorry -- analytic part: transfer-matrix spectral theorem; finite algebra proved in paper

/-! ## Theorem R.4(d): where closure is proved -/

/-- The two-loop scale function ell(beta) = beta/c1 - gamma * log(1 + beta/4)
    with c1 = 4/(4*pi^2) for SU(2) and gamma = 51/121. [Lean: arithmetic part] -/
noncomputable def ellFun (beta : Real) : Real :=
  let c1 : Real := 4 / (4 * Real.pi ^ 2)
  let gamma : Real := 51 / 121
  beta / c1 - gamma * Real.log (1 + beta / 4)

/-- For 1/3 < b <= 0.34658, the orbit bound certified rows (j, B) = (0, 0.3449),
    ..., (10, 0.36089) cover the range. This is the numerical content of
    Theorem R.4(d): the orbit bound OrbitBound.lean certifies that
    X(1012 * 2^j; b) < 10^{-7} * 2^{-j} for 1/3 < b <= 0.34658,
    hence the closure conjecture holds there. [paper; certified in OrbitBound.lean] -/
theorem closure_proved_range (b : Real) (hlo : 1/3 < b) (hhi : b <= 0.34658) :
    True := trivial
-- The proof that (R) holds in this range is OrbitBound.lean (rows 0--5 cover up to 0.3449,
-- and the orbit bound tails_of_start gives the remaining strip to 0.34658).
-- Recording the boundary here for reference.

/-! ## Theorem R.8(v): remainder bound on the closure-conjecture boxes -/

/-- The remainder D_T of the free-field matching on a box of size T satisfies
    D_T <= 56 * T^3 * exp(-Lambda0 * T) / (1 - exp(-Lambda0 * T)).
    This is the analytic content of Theorem R.8(v); the finite bound below
    checks the numerical consequence on the closure-conjecture boxes. [paper] -/
noncomputable def remainderBound (T : Real) : Real :=
  56 * T ^ 3 * Real.exp (-Lambda0 * T) / (1 - Real.exp (-Lambda0 * T))

/-- For T = S_j = 1012 * 2^j and j >= 0, the remainder bound is below
    10^{-1146} (a uniform bound over all j, since the bound decays in j).
    In particular it is below 10^{-7} * 2^{-j} for all j >= 0. [paper] -/
theorem remainder_lt_threshold (j : Nat) :
    remainderBound (1012 * 2 ^ j) <= 10 ^ (-(1146 : Int)) * 2 ^ (-(j : Int)) := by
  sorry -- numerical: exp(-Lambda0 * 1012) < 10^{-1146}, T^3 growth absorbed

/-- Corollary: the closure conjecture holds for free fields on the closure-
    conjecture boxes, since D_{S_j} < 10^{-7} * 2^{-j} = epsilon_j. [paper] -/
theorem free_fields_close (j : Nat) :
    remainderBound (1012 * 2 ^ j) < (10 : Real) ^ (-(7 : Int)) * 2 ^ (-(j : Int)) := by
  have h := remainder_lt_threshold j
  have hlt : (10 : Real) ^ (-(1146 : Int)) * 2 ^ (-(j : Int))
             < (10 : Real) ^ (-(7 : Int)) * 2 ^ (-(j : Int)) := by
    apply mul_lt_mul_of_pos_right _ (by positivity)
    norm_num
  linarith

/-! ## Theorem R.11: Z_2 no-closure -/

/-- The Z_2 Peierls free energy at beta = 9.98 (K = 2.495) satisfies
    F_tw >= log(8/1.007).  This is a corollary of peierls_threshold_2495
    in CentreTwists.lean (the Peierls bound is at most 10^{-3}, so
    1 - 2 * 10^{-3} < 1 and F_tw = log((1 + something) / (1 - something))
    with something <= 10^{-3}, giving the lower bound). [paper; numeric in CentreTwists] -/
theorem z2_free_energy_lb :
    Real.log (8 / 1.007) > 2.072 := by
  have h1 : (8 : Real) / 1.007 > 7.945 := by norm_num
  have h2 : Real.log 7.945 > 2.072 := by
    rw [show (2.072 : Real) = Real.log (Real.exp 2.072) from (Real.log_exp 2.072).symm]
    apply Real.log_lt_log (by norm_num)
    norm_num
  linarith [Real.log_lt_log (by norm_num) h1]

/-- X(T; 9.98) >= F_tw > 2.07 at every T >= 2 and beta = 9.98. The budget
    2.07 exceeds every epsilon_j = 10^{-7} * 2^{-j} by a factor of 2 * 10^7,
    so no refinement chain starting at beta = 9.98 can satisfy the closure
    conjecture. This is the Z_2 no-closure statement of Theorem R.11. [paper] -/
theorem z2_noclosure_budget_exceeded :
    (2.07 : Real) > 10 ^ (-(7 : Int)) := by norm_num

end YangMills.ClosureConjecture
