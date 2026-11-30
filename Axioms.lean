import YangMills
import Lean

/-!
# Axiom audit

`lake env lean Axioms.lean` checks every theorem whose name lies in the
`YangMills` namespace, including private and auxiliary ones. It fails if any of
them depends on an axiom other than `propext`, `Classical.choice` and
`Quot.sound`; this also excludes `sorryAx` and `Lean.ofReduceBool`. It then
prints the axioms of the main results individually.
-/

open Lean Elab Command

/-- Collect every theorem in the `YangMills` namespace and check its axioms. -/
elab "#audit_yang_mills" : command => do
  let env ← getEnv
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc n info =>
    match info with
    | .thmInfo _ => if (`YangMills).isPrefixOf (privateToUserName n) then acc.push n else acc
    | _ => acc
  if names.isEmpty then
    throwError "no theorem in the YangMills namespace"
  let mut bad : Array MessageData := #[]
  for n in names do
    let axs ← collectAxioms n
    let extra := axs.filter (fun a => !standard.contains a)
    unless extra.isEmpty do
      bad := bad.push m!"{n}: {extra}"
  unless bad.isEmpty do
    throwError m!"theorems with non-standard axioms:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"{names.size} theorems in the YangMills namespace checked: each depends at most on propext, Classical.choice and Quot.sound."

#audit_yang_mills

/-! ## Main results -/

#print axioms YangMills.nogo_no_gapped_limit
#print axioms YangMills.limit_ratio_le
#print axioms YangMills.holleyStroock_poincare
#print axioms YangMills.holleyStroock_entropy
#print axioms YangMills.window_entered
#print axioms YangMills.wilsonAction_osc_le
#print axioms YangMills.cube_bianchi
#print axioms YangMills.corrAction_var_per_volume_unbounded
#print axioms YangMills.StrongCoupling.wilson_threshold_d4
#print axioms YangMills.StrongCoupling.gap_d4
#print axioms YangMills.StrongCoupling.zonal_final
#print axioms YangMills.StrongCoupling.GaugeFix.twelve_neighbours
#print axioms YangMills.StrongCoupling.BlockGauge.invisible_classes
#print axioms YangMills.StrongCoupling.StarThreshold.sevenSys_unique
#print axioms YangMills.StrongCoupling.StarThreshold.lam_lt_one_iff_beta
#print axioms YangMills.StrongCoupling.StarThreshold.svalues
#print axioms YangMills.StrongCoupling.StarThreshold.half_of_large
#print axioms YangMills.StrongCoupling.StarThreshold.gap_constant
#print axioms YangMills.StrongCoupling.StarThreshold.uniform_numbers_7_20
#print axioms YangMills.GapFree.ascent_decay
#print axioms YangMills.GapFree.log_gap_constant
#print axioms YangMills.GapFree.fixed_point_bracket
#print axioms YangMills.OneCube.Chebyshev.prod_identity
#print axioms YangMills.OneCube.Fourier.L10
#print axioms YangMills.OneCube.Haar.L12_S
#print axioms YangMills.OneCube.Counting.L13
#print axioms YangMills.CentreTwists.twist_ratio_bounds
#print axioms YangMills.CentreTwists.datum_twist
#print axioms YangMills.CentreTwists.peierls_threshold_2127
#print axioms YangMills.CentreTwists.peierls_threshold_2495
#print axioms YangMills.CentreTwists.twistEater_commutator
#print axioms YangMills.CentreTwists.abelian_slice_cost
#print axioms YangMills.TwoSources.holder_sector
#print axioms YangMills.TwoSources.compensation_sector
#print axioms YangMills.TwoSources.compensation_final
#print axioms YangMills.TwoSources.logconvex_sum
#print axioms YangMills.TwoSources.chi_orth
#print axioms YangMills.TwoSources.fourier_inversion
#print axioms YangMills.TwoSources.flux_small
#print axioms YangMills.TwoSources.flux_zero_large
#print axioms YangMills.TwoSources.twist_of_Ftw
#print axioms YangMills.TwoSources.trace_sandwich
#print axioms YangMills.TwoSources.sheet_expansion
#print axioms YangMills.TwoSources.datum_flux_log
#print axioms YangMills.QuasiLeeYang.cayley_re_neg_iff
#print axioms YangMills.QuasiLeeYang.vieta_norm
#print axioms YangMills.QuasiLeeYang.stack_on_line
#print axioms YangMills.QuasiLeeYang.vortex_pos
#print axioms YangMills.QuasiLeeYang.standing_wave_poly
#print axioms YangMills.QuasiLeeYang.knot_invariance
#print axioms YangMills.QuasiLeeYang.knot_independent
#print axioms YangMills.QuasiLeeYang.area_bound
#print axioms YangMills.QuasiLeeYang.theoremA_tail
#print axioms YangMills.QuasiLeeYang.fluxCrit_values
#print axioms YangMills.QuasiLeeYang.theoremA_domain
#print axioms YangMills.QuasiLeeYang.theoremB
#print axioms YangMills.QuasiLeeYang.theoremB_zstar
#print axioms YangMills.QuasiLeeYang.eps_rKP
#print axioms YangMills.QuasiLeeYang.disc_consistency
#print axioms YangMills.QuasiLeeYang.critical_width
#print axioms YangMills.QuasiLeeYang.KN_threshold
#print axioms YangMills.QuasiLeeYang.coef_tail
#print axioms YangMills.QuasiLeeYang.zstar_implies_HZ
#print axioms YangMills.QuasiLeeYang.halfplane_model
#print axioms YangMills.QuasiLeeYang.stagger_plaquette_odd
#print axioms YangMills.QuasiLeeYang.plus_arith
#print axioms YangMills.QuasiLeeYang.critflux_width
#print axioms YangMills.QuasiLeeYang.strip_cos_lower
#print axioms YangMills.QuasiLeeYang.strip_optimal
#print axioms YangMills.QuasiLeeYang.heat_strip
#print axioms YangMills.QuasiLeeYang.jensen_constant
#print axioms YangMills.Ledger.matched_mem
#print axioms YangMills.Ledger.orbit_chain
#print axioms YangMills.Ledger.ledger_bound
#print axioms YangMills.Ledger.ladder_length
#print axioms YangMills.Ledger.ladder_size
#print axioms YangMills.Ledger.step_scaling_defect
#print axioms YangMills.OneBox.gap_of_pressure
#print axioms YangMills.OneBox.onebox_bound
#print axioms YangMills.OneBox.onebox_gap
#print axioms YangMills.OneBox.endpoint_le
#print axioms YangMills.OneBox.ref_iterate_le
#print axioms YangMills.OneBox.onebox_size
#print axioms YangMills.OneBox.orb_drop
#print axioms YangMills.OneBox.barrier_chain
#print axioms YangMills.OneBox.barrier_gap
#print axioms YangMills.StarCert.ratio_le
#print axioms YangMills.StarCert.q_admissible_third
#print axioms YangMills.StarCert.starBound_third
#print axioms YangMills.StarCert.starBound_seven_twentieths
#print axioms YangMills.StarCert.xstar_lower
#print axioms YangMills.StarCert.certificate_of_star
#print axioms YangMills.StarCert.certificate_third
#print axioms YangMills.StarCert.oneloop_step_lt_third
#print axioms YangMills.FreePressure.omega_le
#print axioms YangMills.FreePressure.gap_le
#print axioms YangMills.FreePressure.mode_ge
#print axioms YangMills.FreePressure.exp_pi_lt
#print axioms YangMills.FreePressure.exp_neg_pi_gt
#print axioms YangMills.FreePressure.free_pressure_ge
#print axioms YangMills.FreePressure.free_pressure_gt
#print axioms YangMills.FreePressure.singlet_pressure_gt
#print axioms YangMills.FreePressure.free_violates
#print axioms YangMills.FreePressure.singlet_violates
#print axioms YangMills.Tuning.side_of_rungs
#print axioms YangMills.Tuning.scale_step
#print axioms YangMills.Tuning.scale_iterate
#print axioms YangMills.Tuning.scale_rungs
#print axioms YangMills.Tuning.twoloop_lipschitz
#print axioms YangMills.Tuning.log_incr_le
#print axioms YangMills.Tuning.twoloop_lower_incr
#print axioms YangMills.Tuning.twoloop_strictMono
#print axioms YangMills.Tuning.twoloop_lower
#print axioms YangMills.Tuning.su2_twoloop_endpoint
#print axioms YangMills.Refinement.trace_log_nonneg
#print axioms YangMills.Refinement.small_pressure_gap
#print axioms YangMills.Refinement.pressure_forces
#print axioms YangMills.Refinement.free_short
#print axioms YangMills.Refinement.free_gap_short
#print axioms YangMills.Refinement.singlet_short
#print axioms YangMills.RefinementBound.geom_sum_lt
#print axioms YangMills.RefinementBound.refine_chain
#print axioms YangMills.RefinementBound.refine_pressure
#print axioms YangMills.RefinementCompare.comparison_insufficient
#print axioms YangMills.RefinementCompare.refine_of_small
#print axioms YangMills.RefinementCompare.refine_of_small_all
#print axioms YangMills.RefinementCompare.small_forces_gap
#print axioms YangMills.OrbitBound.powLB_le
#print axioms YangMills.OrbitBound.pow_gt_of_cert
#print axioms YangMills.OrbitBound.row0
#print axioms YangMills.OrbitBound.row1
#print axioms YangMills.OrbitBound.row2
#print axioms YangMills.OrbitBound.row3
#print axioms YangMills.OrbitBound.row4
#print axioms YangMills.OrbitBound.row5
#print axioms YangMills.OrbitBound.row7
#print axioms YangMills.OrbitBound.row10
#print axioms YangMills.OrbitBound.doubling_ratio
#print axioms YangMills.OrbitBound.ratio_lt_half
#print axioms YangMills.OrbitBound.tails_of_start
#print axioms YangMills.OrbitBound.refine_of_tail
#print axioms YangMills.OrbitBound.log_witness
#print axioms YangMills.OrbitBound.fixedbox_witness
#print axioms YangMills.OrbitBound.telescope_pos
#print axioms YangMills.OrbitBound.exp_sub_one_le
#print axioms YangMills.OrbitBound.doubling_step
#print axioms YangMills.OrbitBound.four_doublings
#print axioms YangMills.OrbitBound.orbit_pressure
#print axioms YangMills.OrbitBound.orbit_of_refine
#print axioms YangMills.OrbitBound.rung_step_le
#print axioms YangMills.OrbitBound.remainder_le
#print axioms YangMills.OrbitBound.K_lt
#print axioms YangMills.OrbitBound.vplus_le
#print axioms YangMills.TwoDoublings.two_doublings
#print axioms YangMills.TwoDoublings.datum_at_four
#print axioms YangMills.TwoDoublings.top_value
#print axioms YangMills.TwoDoublings.constant_improves
#print axioms YangMills.TwoDoublings.tail_below_threshold
#print axioms YangMills.TwoDoublings.vanish_of_exp
#print axioms YangMills.TwoDoublings.vanish_of_geom
#print axioms YangMills.TwoDoublings.gamma_moment
#print axioms YangMills.FractionalSteps.logsum_convex
#print axioms YangMills.FractionalSteps.elongation_convex
#print axioms YangMills.FractionalSteps.side_factor
#print axioms YangMills.FractionalSteps.compose_three
#print axioms YangMills.FractionalSteps.frac_step
#print axioms YangMills.FractionalSteps.frac_step_nat
#print axioms YangMills.FractionalSteps.chain_two_thousandths
#print axioms YangMills.FractionalSteps.orbit_datum_frac
#print axioms YangMills.FractionalSteps.constant_ratio
#print axioms YangMills.StarTower.hadamard_orthogonal
#print axioms YangMills.StarTower.chi_symm
#print axioms YangMills.StarTower.chi_zero
#print axioms YangMills.StarTower.chi_sq
#print axioms YangMills.StarTower.reverse_construction
#print axioms YangMills.StarTower.twisted_of_branches
#print axioms YangMills.StarTower.index_le_sum
#print axioms YangMills.StarTower.index_shift
#print axioms YangMills.StarTower.derangements_two
#print axioms YangMills.StarTower.derangements_three
#print axioms YangMills.StarTower.derangements_four
#print axioms YangMills.StarTower.derangements_four_pairs
#print axioms YangMills.StarTower.shuffle_coefficients
#print axioms YangMills.StarTower.log_step
#print axioms YangMills.StarTower.posPart_sum_le
#print axioms YangMills.StarTower.tower_step
#print axioms YangMills.StarTower.tower_closes
#print axioms YangMills.StarTower.base_rung
#print axioms YangMills.StarTower.le_of_log_le
#print axioms YangMills.StarTower.first_step_scale
#print axioms YangMills.StarTower.first_step
#print axioms YangMills.QuasiHeatFlow.char_step
#print axioms YangMills.QuasiHeatFlow.clebsch_gordan
#print axioms YangMills.QuasiHeatFlow.clebsch_gordan_wall
#print axioms YangMills.QuasiHeatFlow.quasi_heat_flow
#print axioms YangMills.QuasiHeatFlow.leak_sum
#print axioms YangMills.QuasiHeatFlow.leak
#print axioms YangMills.QuasiHeatFlow.dim_sum
#print axioms YangMills.QuasiHeatFlow.dim_conserved
#print axioms YangMills.QuasiHeatFlow.mult_succ_zero
#print axioms YangMills.QuasiHeatFlow.mult_succ_succ
#print axioms YangMills.QuasiHeatFlow.mult_eq_zero
#print axioms YangMills.QuasiHeatFlow.mult_flow
#print axioms YangMills.QuasiHeatFlow.tensor_dim
#print axioms YangMills.QuasiHeatFlow.riccati_root
#print axioms YangMills.QuasiHeatFlow.riccati_pos
#print axioms YangMills.QuasiHeatFlow.heat_damps
#print axioms YangMills.QuasiHeatFlow.reverse_time
#print axioms YangMills.FirstStepWide.wide_row
#print axioms YangMills.FirstStepWide.wide_scale
#print axioms YangMills.FirstStepWide.wide_step
#print axioms YangMills.SurfaceGrowth.vertex_ineq
#print axioms YangMills.SurfaceGrowth.root_value
#print axioms YangMills.SurfaceGrowth.kappa_mu
#print axioms YangMills.SurfaceGrowth.count_of_weight
#print axioms YangMills.SurfaceGrowth.exp_alpha_d_le
#print axioms YangMills.SurfaceGrowth.surface_sum
#print axioms YangMills.SurfaceGrowth.budget
#print axioms YangMills.SurfaceGrowth.x2024
#print axioms YangMills.DenseSites.star_card
#print axioms YangMills.DenseSites.star_overlap
#print axioms YangMills.DenseSites.pairs_card
#print axioms YangMills.DenseSites.triangles_card
#print axioms YangMills.DenseSites.triangle_partitions
#print axioms YangMills.DenseSites.partial_star_min
#print axioms YangMills.DenseSites.near_dense_supports
#print axioms YangMills.DenseSites.seam_matchings
#print axioms YangMills.DenseSites.seam_inclusion_exclusion
#print axioms YangMills.DenseSites.cbox_lt
#print axioms YangMills.DenseSites.minimal_dense
#print axioms YangMills.DenseSites.three_cubes
#print axioms YangMills.DenseSites.seven_cubes
#print axioms YangMills.DenseSites.thi_eq
#print axioms YangMills.DenseSites.core_ratio
#print axioms YangMills.DenseSites.core_bound
#print axioms YangMills.DenseSites.core_sum
#print axioms YangMills.DenseSites.x4048
#print axioms YangMills.DenseSites.second_strip
#print axioms YangMills.CubeContinuations.cubes_through_plaquette
#print axioms YangMills.CubeContinuations.tree_le
#print axioms YangMills.CubeContinuations.fixed1
#print axioms YangMills.CubeContinuations.fixed2
#print axioms YangMills.CubeContinuations.family1
#print axioms YangMills.CubeContinuations.cbox2
#print axioms YangMills.CubeContinuations.family2
#print axioms YangMills.CubeContinuations.patch_norm_sum
#print axioms YangMills.StepEnergy.mul_exp_neg_le
#print axioms YangMills.StepEnergy.weight_le
#print axioms YangMills.StepEnergy.mouth_bound
#print axioms YangMills.StepEnergy.width_avg
#print axioms YangMills.StepEnergy.width_bound
#print axioms YangMills.StepEnergy.factor_one_loop
#print axioms YangMills.StepEnergy.factor_crossover
#print axioms YangMills.StepEnergy.exp_sub_one_le
#print axioms YangMills.StepEnergy.doubling_ratio
#print axioms YangMills.BaseBox.base_box
#print axioms YangMills.BaseBox.step_box
#print axioms YangMills.BaseBox.four_dvd
#print axioms YangMills.BaseBox.tau_scale
#print axioms YangMills.BaseBox.one_step
#print axioms YangMills.BaseBox.one_step_log
#print axioms YangMills.BaseBox.base_rung
#print axioms YangMills.BaseBox.rise_small
#print axioms YangMills.BaseBox.gap_k9
#print axioms YangMills.Surgery.c_one
#print axioms YangMills.Surgery.c_two
#print axioms YangMills.Surgery.c_three
#print axioms YangMills.Surgery.fact_submul
#print axioms YangMills.Surgery.c_submul
#print axioms YangMills.Surgery.seam_prod
#print axioms YangMills.Surgery.push_one
#print axioms YangMills.Surgery.nu_two
#print axioms YangMills.Surgery.contact
#print axioms YangMills.Surgery.self_contact
#print axioms YangMills.Surgery.nonsimple
#print axioms YangMills.Surgery.two_cubes
#print axioms YangMills.Surgery.cube_chain
#print axioms YangMills.Surgery.psi_value
#print axioms YangMills.Surgery.t_le
#print axioms YangMills.Surgery.rho_le
#print axioms YangMills.Surgery.emb_part
#print axioms YangMills.Surgery.fixed_point
#print axioms YangMills.Surgery.cluster_part
#print axioms YangMills.Surgery.cycle_half
#print axioms YangMills.Surgery.u_lo
#print axioms YangMills.Surgery.theta_two
#print axioms YangMills.Surgery.theta_bounds
#print axioms YangMills.Surgery.join_quarter
#print axioms YangMills.Surgery.rhoS_le
#print axioms YangMills.Surgery.sheet_fixed_point
#print axioms YangMills.Surgery.sheet_part
#print axioms YangMills.Surgery.strip_budget
