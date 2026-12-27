import IU222Printed

open Lean IU16410 IU823FO IU821FO IU221FO IU222FO IU222FO.Decode IU223FO.Slice
open IU222FO.Dyadic IU222FO.Decode.Stopping IU222FO.Decode.Directions
universe u
set_option autoImplicit false
#check (@IU222FO.Decode.Switch.no_separation :
    ∀ {M : Model.{u}} {T L : N M → Real M → N M} {f g : Fn M} {k n b d : N M}
      {G : M.obj} {x C E : Real M}, AD M → Obstruction x n G C E → Chart k f →
      n ≤ pow k → Indices M T → Chart d g → 0 < d →
      ¬ Separated k f G E n T b d L g)
#check (IU222FO.Decode.Stopping.support_or_penalty :
  ∀ M : Model.{u}, AD M → (FiniteSlices M ∧ Unordered M ∧ Singleton M) ∨
    ∃ x n G C E k f, Remaining (M:=M) x n G C E k f ∧
      ∀ d, 0 < d → pow (S n) < pow d → eight M < pow d →
        ∃ g p T U V, Chart d g ∧ Chart (twice d) p ∧ Obstacle k f G E n d T U V g p)
#check IU222FO.FiniteSlices
#check IU222FO.Unordered
#check IU222FO.Singleton
#check IU222FO.Decode.Stopping.Full
#check IU222FO.Decode.Stopping.Obstacle
#check (IU222FO.support_of_ad :
  ∀ M : IU823FO.Model.{u}, IU823FO.AD M → FiniteSlices M ∧ Unordered M ∧ Singleton M)
#check (IU222FO.printed_unordered_support_2_2_2 :
  ∀ M : IU823FO.Model.{u}, IU823FO.AD M → Unordered M ∧ Singleton M)

#check (IU222FO.finite_slices_of_ad :
  ∀ M : IU823FO.Model.{u}, IU823FO.AD M →
  ∀ H, unary M H → ∀ (a : Real M) (i : M.obj),
    ∃ K, FiniteIn M K ∧ DegreeSet M K ∧ Typical M (single M i) (fun t =>
      let x := join a (IU222FO.row M t i)
      let B := IU823FO.read M H (degree x)
      M.sub K B ∧ ∀ d, M.mem d B → ¬ M.mem d K → Cone M x d))

#check (IU222FO.printed_unordered_support_decomposition :
  ∀ M : IU823FO.Model.{u}, IU823FO.AD M →
  ∀ I K a H, CountableIn M I → CountableIn M K → Rows M I a →
    FamilyInput M I K H →
    ∃ L B Z, (∀ k, M.mem k K →
      Fixed M I (IU823FO.read M L k) (IU823FO.read M B k) (IU823FO.read M Z k)) ∧
    Typical M I (fun r => ∀ k, M.mem k K →
      let H' := IU823FO.read M H k
      let L' := IU823FO.read M L k
      let B' := IU823FO.read M B k
      let Z' := IU823FO.read M Z k
      (∀ d, M.mem d (Output M I a H' r) ↔ ∃ F, M.mem F L' ∧ M.mem d (Piece M a B' r F)) ∧
      (∀ F G, M.mem F L' → M.mem G L' → F ≠ G →
        ∀ d, M.mem d (Piece M a B' r F) → ¬ M.mem d (Piece M a B' r G)) ∧
      ∀ F, M.mem F L' →
        IU222FO.Size M (Piece M a B' r F) (asN M (IU823FO.read M Z' F)) ∧
        ∀ d, M.mem d (Piece M a B' r F) ↔ M.mem d (Output M I a H' r) ∧
          ∀ i, M.mem i F ↔ M.mem i I ∧ Cone M (X M a r i) d))

#check (IU222FO.printed_singleton_essential :
  ∀ M : IU823FO.Model.{u}, IU823FO.AD M →
  ∀ I a Y, CountableIn M I → Rows M I a → OneOutput M I Y →
    ∃ F, Head M I F ∧ Typical M I (fun r => Exact M I F a r (Output M I a Y r)) ∧
      ∀ i, M.mem i I → (M.mem i F ↔ Positive M (extended M I)
        (fun r => Output M I a Y (restrict M I r) ≠ Output M I a Y (replaceRow M I i r))))

#print IU823FO.AD
#print IU222FO.FiniteSlices
#print IU222FO.Unordered
#print IU222FO.FamilyInput
#print IU222FO.Decomposition
#print IU222FO.Fixed
#print IU222FO.Piece
#print IU222FO.Partition
#print IU222FO.Exact
#print IU222FO.Cone
#print IU222FO.Singleton
#print IU222FO.Essential
#print IU222FO.changed
#print IU222FO.Typical
#check IU222FO.Decode.Switch.Symmetry.safe
#check IU222FO.Decode.Switch.Symmetry.edge
#check IU222FO.Decode.Switch.nextObsD
#check IU222FO.Decode.Switch.observation_change
#check IU222FO.Decode.Switch.activeD
#check IU222FO.Decode.Switch.turnD
#check IU222FO.Decode.Switch.turn_info
#check IU222FO.Decode.Switch.turn_obs
#check IU222FO.Decode.Switch.cost_turn
#check IU222FO.Decode.Switch.cell_turn
#check IU222FO.Decode.Switch.branch_turn
#check IU222FO.Decode.Switch.carry_score
#check IU222FO.Decode.Switch.one_price
#check IU222FO.Decode.Switch.dist_total
#check IU222FO.Decode.Switch.control
#check IU222FO.Decode.Switch.tintD
#check IU222FO.Decode.Switch.delayD
#check IU222FO.Decode.Switch.tint_cases
#check IU222FO.Decode.Switch.different
#check IU222FO.Decode.Switch.lagD
#check IU222FO.Decode.Switch.gateD
#check IU222FO.Decode.Switch.gate_bit
#check IU222FO.Decode.Switch.gate_le
#check IU222FO.Decode.Switch.tap_before
#check IU222FO.Decode.Switch.gate_invol
#check IU222FO.Decode.Switch.gate_agree
#check IU222FO.Decode.Switch.gate_symmetry
#check IU222FO.Decode.Switch.gate_lag
#check IU222FO.Decode.Switch.gate_control
#check IU222FO.Decode.Switch.dualBitD
#check IU222FO.Decode.Switch.dualD
#check IU222FO.Decode.Switch.dual_bit
#check IU222FO.Decode.Switch.dual_keeps
#check IU222FO.Decode.Switch.dual_invol
#check IU222FO.Decode.Switch.dual_agree
#check IU222FO.Decode.Switch.dual_end
#check IU222FO.Decode.Switch.index_eq
#check IU222FO.Decode.Switch.dual_next
#check IU222FO.Decode.Switch.toggle_sign
#check IU222FO.Decode.Switch.gate_chi
#check IU222FO.Decode.Switch.gate_coeff
#check IU222FO.Decode.Switch.leadD
#check IU222FO.Decode.Switch.leading
#check IU222FO.Decode.Switch.Lead.le
#check IU222FO.Decode.Switch.Lead.unique
#check IU222FO.Decode.Switch.dark
#check IU222FO.Decode.Switch.lead_lower
#check IU222FO.Decode.Switch.lead_restore
#check IU222FO.Decode.Switch.sectorD
#check IU222FO.Decode.Switch.sector_local
#check IU222FO.Decode.Switch.route_lt
#check IU222FO.Decode.Switch.channel_lead
#check IU222FO.Decode.Switch.exclusive
#check IU222FO.Decode.Switch.markedR
#check IU222FO.Decode.Switch.dual_family
#check IU222FO.Decode.Switch.landingD
#check IU222FO.Decode.Switch.leavingD
#check IU222FO.Decode.Switch.landing_local
#check IU222FO.Decode.Switch.pack_point
#check IU222FO.Decode.Switch.pack
#check IU222FO.Decode.Switch.warpD
#check IU222FO.Decode.Switch.compare_mass
#check IU222FO.Decode.Switch.sector_bound
#check IU222FO.Decode.Switch.lowD
#check IU222FO.Decode.Switch.low_point
#check IU222FO.Decode.Switch.md_pos
#check IU222FO.Decode.Switch.coverage
#check IU222FO.Decode.Switch.dual_bound
#check IU222FO.Decode.Switch.toggle_le
#check IU222FO.Decode.Switch.toggle_symmetry
#check IU222FO.Decode.Switch.toggle_lag
#check IU222FO.Decode.Switch.toggle_control
#check IU222FO.Decode.Switch.mass_sub
#check IU222FO.Decode.Switch.coeff_sub
#check IU222FO.Decode.Switch.flip_coeff
#check IU222FO.Decode.Switch.driftD
#check IU222FO.Decode.Switch.pulseD
#check IU222FO.Decode.Switch.drift_norm
#check IU222FO.Decode.Switch.pulse_norm
#check IU222FO.Decode.Switch.drift_budget
#check IU222FO.Decode.Switch.pulse_budget
#check IU222FO.Decode.Switch.gap
#check IU222FO.Decode.Switch.recenterD
#check IU222FO.Decode.Switch.recenter_zero
#check IU222FO.Decode.Switch.affine_energy
#check IU222FO.Decode.Switch.spread_eval
#check IU222FO.Decode.Switch.variance_identity
#check IU222FO.Decode.Switch.center_jump
#check IU222FO.Decode.Switch.center_drifts
#check IU222FO.Decode.Switch.center_pulses
#check IU222FO.Decode.Switch.pair_gap
#check IU222FO.Decode.Switch.nweight
#check IU222FO.Decode.Switch.prodD
#check IU222FO.Decode.Switch.prod0
#check IU222FO.Decode.Switch.prodS
#check IU222FO.Decode.Switch.normD
#check IU222FO.Decode.Switch.othersD
#check IU222FO.Decode.Switch.otherI
#check IU222FO.Decode.Switch.disc_eq
#check IU222FO.Decode.Switch.factorD
#check IU222FO.Decode.Switch.xAxisD
#check IU222FO.Decode.Switch.yAxisD
#check IU222FO.Decode.Switch.radius_pos
#check IU222FO.Decode.Switch.radius_eq
#check IU222FO.Decode.Switch.prod_bound
#check IU222FO.Decode.Switch.sq_mono
#check IU222FO.Decode.Switch.x_pos
#check IU222FO.Decode.Switch.y_pos
#check IU222FO.Decode.Switch.chord_pos
#check IU222FO.Decode.Switch.chord_identity
#check IU222FO.Decode.Switch.δ_pos
#check IU222FO.Decode.Switch.chord_unit
#check IU222FO.Decode.Switch.chord_le
#check IU222FO.Decode.Switch.radius_bounds
#check IU222FO.Decode.Switch.chord_estimate
#check IU222FO.Decode.Switch.spokeD
#check IU222FO.Decode.Switch.spokeI
#check IU222FO.Decode.Switch.waveD
#check IU222FO.Decode.Switch.waveR
#check IU222FO.Decode.Switch.wave0
#check IU222FO.Decode.Switch.waveS
#check IU222FO.Decode.Switch.wave_flat
#check IU222FO.Decode.Switch.kernelD
#check IU222FO.Decode.Switch.kernel0
#check IU222FO.Decode.Switch.wave_idle
#check IU222FO.Decode.Switch.wave_pair
#check IU222FO.Decode.Switch.kernelS
#check IU222FO.Decode.Switch.attD
#check IU222FO.Decode.Switch.att_step
#check IU222FO.Decode.Switch.δ_gap
#check IU222FO.Decode.Switch.datumI
#check IU222FO.Decode.Switch.rowI
#check IU222FO.Decode.Switch.attenuation
#check IU222FO.Decode.Switch.stream_kernel
#check IU222FO.Decode.Switch.dot_flip
#check IU222FO.Decode.Switch.diff_energy
#check IU222FO.Decode.Switch.self_dist
#check IU222FO.Decode.Switch.image_norm
#check IU222FO.Decode.Switch.grid_size
#check IU222FO.Decode.Switch.near_estimate
#check IU222FO.Decode.Switch.far_estimate
#check IU222FO.Decode.Switch.labelD
#check IU222FO.Decode.Switch.labels
#check IU222FO.Decode.Switch.bounded
#check IU222FO.Decode.Switch.schwarz_n
#check IU222FO.Decode.Switch.total_energy
#check IU222FO.Decode.Switch.energy_bound
#check IU222FO.Decode.Switch.mate_sum
#check IU222FO.Decode.Switch.matched_error
#check IU222FO.Decode.Switch.compositeD
#check IU222FO.Decode.Switch.actual_near
#check IU222FO.Decode.Switch.norm_witness
#check IU222FO.Decode.Switch.dot_diff
#check IU222FO.Decode.Switch.lower_total
#check IU222FO.Decode.Switch.upper_total
#check IU222FO.Decode.Switch.test_total
#check IU222FO.Decode.Switch.actual_far
#check IU222FO.Decode.Switch.separated_lower
#check IU222FO.Decode.Switch.rare
#check IU222FO.Decode.Switch.weight_bound
#check IU222FO.Decode.Switch.large_mean
#check IU222FO.Decode.Switch.small_mean
#check IU222FO.Decode.Switch.deltaD
#check IU222FO.Decode.Switch.delta_pos
#check IU222FO.Decode.Switch.wide_mean
#check IU222FO.Decode.Switch.diffD
#check IU222FO.Decode.Switch.innerD
#check IU222FO.Decode.Switch.spreadD
#check IU222FO.Decode.Switch.width_swap
#check IU222FO.Decode.Switch.costsD
#check IU222FO.Decode.Switch.costs_swap
#check IU222FO.Decode.Switch.bankD
#check IU222FO.Decode.Switch.flickD
#check IU222FO.Decode.Switch.costs_bound
#check IU222FO.Decode.Switch.width_gap
#check IU222FO.Decode.Switch.width_upper
#check IU222FO.Decode.Switch.selector
#check IU222FO.Decode.Switch.finite_approx
#check IU222FO.Decode.Switch.prod_congr
#check IU222FO.Decode.Switch.label_eq
#check IU222FO.Decode.Switch.image_approx
#check IU222FO.Decode.Switch.pass_quiet
#check IU222FO.Decode.Switch.pass_broad
#check IU222FO.Decode.Switch.pressure_impossible
#check IU222FO.Decode.Switch.norm_pos
#check IU222FO.Decode.Switch.cap_pos
#check IU222FO.Decode.Switch.image_bound
#check IU222FO.Decode.Switch.enough
#check IU222FO.Decode.Switch.cap_enough
#check IU222FO.Decode.Switch.squeeze
#check IU222FO.Decode.Switch.inconsistent
#check IU222FO.Decode.Switch.rare_late
#check IU222FO.Decode.Switch.apartD
#check IU222FO.Decode.Switch.holdsD
#check IU222FO.Decode.Switch.outer_cut
#check IU222FO.Decode.Switch.hold_ae
#check IU222FO.Decode.Switch.broad_from
#check IU222FO.Decode.Switch.broad_cut
#check IU222FO.Decode.Switch.fineD
#check IU222FO.Decode.Switch.settledD
#check IU222FO.Decode.Switch.steadyD
#check IU222FO.Decode.Switch.steady_up
#check IU222FO.Decode.Switch.reach_steady
#check IU222FO.Decode.Switch.bound_up
#check IU222FO.Decode.Switch.scale_family
#check IU222FO.Decode.Switch.laggingD
#check IU222FO.Decode.Switch.anti_lag
#check IU222FO.Decode.Switch.grid_family
#check IU222FO.Decode.Switch.calibrate
#check IU222FO.Decode.Switch.actual_soft
#check IU222FO.Decode.Switch.soft_at
#check IU222FO.Decode.Switch.soft_family
#check IU222FO.Decode.Switch.common3
#check IU222FO.Decode.Switch.bank_control
#check IU222FO.Decode.Switch.simultaneous_scale
#check IU222FO.Decode.Switch.soft_cut
#check IU222FO.Decode.Switch.no_separation
#check IU222FO.Decode.Switch.simultaneous
#check IU222FO.Decode.Switch.generic_anchor
#check IU222FO.Decode.Switch.joint_anchor
#check IU222FO.Decode.Stopping.offD
#check IU222FO.Decode.Stopping.off_le
#check IU222FO.Decode.Stopping.billD
#check IU222FO.Decode.Stopping.rest
#check IU222FO.Decode.Stopping.rest_le
#check IU222FO.Decode.Stopping.complement_charge
#check IU222FO.Decode.Stopping.off_cost
#check IU222FO.Decode.Stopping.bill_piece
#check IU222FO.Decode.Stopping.penalty_charge
#check IU222FO.Decode.Stopping.spentD
#check IU222FO.Decode.Stopping.haltD
#check IU222FO.Decode.Stopping.halt_le
#check IU222FO.Decode.Stopping.tally_known
#check IU222FO.Decode.Stopping.halt_past
#check IU222FO.Decode.Stopping.stopped_bound
#check IU222FO.Decode.Stopping.layers_below
#check IU222FO.Decode.Stopping.reserveD
#check IU222FO.Decode.Stopping.reserve_le
#check IU222FO.Decode.Stopping.reserve_one
#check IU222FO.Decode.Stopping.reserve_sum
#check IU222FO.Decode.Stopping.stopped_total
#check IU222FO.Decode.Stopping.stopped_penalty
#check IU222FO.Decode.Stopping.strainD
#check IU222FO.Decode.Stopping.strain_le
#check IU222FO.Decode.Stopping.strain_past
#check IU222FO.Decode.Stopping.penalty_formula
#check IU222FO.Decode.Stopping.penalty_tail
#check IU222FO.Decode.Stopping.Bank.row
#check IU222FO.Decode.Stopping.Bank.sum
#check IU222FO.Decode.Stopping.cappedD
#check IU222FO.Decode.Stopping.tooHighD
#check IU222FO.Decode.Stopping.coBoundD
#check IU222FO.Decode.Stopping.block_bound
#check IU222FO.Decode.Stopping.no_unbounded
#check IU222FO.Decode.Stopping.controlledD
#check IU222FO.Decode.Stopping.control_ae
#check IU222FO.Decode.Stopping.grid_strain
#check IU222FO.Decode.Stopping.grid_observed
#check IU222FO.Decode.Stopping.grid_penalty
#check IU222FO.Decode.Stopping.penalty_ae
#check IU222FO.Decode.Stopping.pricedD
#check IU222FO.Decode.Stopping.price_cap
#check IU222FO.Decode.Stopping.tally_cast
#check IU222FO.Decode.Stopping.sum_one
#check IU222FO.Decode.Stopping.cover_tally
#check IU222FO.Decode.Stopping.other_word
#check IU222FO.Decode.Stopping.costsD
#check IU222FO.Decode.Stopping.costs_cap
#check IU222FO.Decode.Stopping.pickedD
#check IU222FO.Decode.Stopping.guideD
#check IU222FO.Decode.Stopping.guide_range
#check IU222FO.Decode.Stopping.guide_known
#check IU222FO.Decode.Stopping.three_labels
#check IU222FO.Decode.Stopping.guide_at
#check IU222FO.Decode.Stopping.tracked_cap
#check IU222FO.Decode.Stopping.debit_bound
#check IU222FO.Decode.Stopping.debit_capped
#check IU222FO.Decode.Stopping.Bundle.sum
#check IU222FO.Decode.Stopping.Bundle.bank
#check IU222FO.Decode.Stopping.bundle_strain
#check IU222FO.Decode.Stopping.bundle_debit
#check IU222FO.Decode.Stopping.bundle_due
#check IU222FO.Decode.Stopping.cappedBundleD
#check IU222FO.Decode.Stopping.dueBundleD
#check IU222FO.Decode.Stopping.simultaneous_penalty
#check IU222FO.Decode.Stopping.reliableD
#check IU222FO.Decode.Stopping.guide_penalty
#check IU222FO.Decode.Stopping.pay
#check IU222FO.Decode.Stopping.nine_val
#check IU222FO.Decode.Stopping.nCube
#check IU222FO.Decode.Stopping.complement_bound
#check IU222FO.Decode.Stopping.cubic_arith
#check IU222FO.Decode.Stopping.cubic
#check IU222FO.Decode.Stopping.guide_smooth
#check IU222FO.Decode.Stopping.strain_scale
#check IU222FO.Decode.Stopping.penalty_scale
#check IU222FO.Decode.Stopping.upgrade
#check IU222FO.Decode.Stopping.all_depth_penalty
#check IU222FO.Decode.Stopping.paid_at
#check IU222FO.Decode.Stopping.ceiling_mono
#check IU222FO.Decode.Stopping.common_penalty
#check IU222FO.Decode.Stopping.joint_penalty
#check IU222FO.Decode.Stopping.charged_obstacle
#check IU222FO.Decode.Stopping.support_or_penalty
#check IU222FO.Decode.Stopping.paletteD
#check IU222FO.Decode.Stopping.palette_eq
#check IU222FO.Decode.Stopping.palette_partition
#check IU222FO.Decode.Stopping.wordsD
#check IU222FO.Decode.Stopping.words_all
#check IU222FO.Decode.Stopping.words_step
#check IU222FO.Decode.Stopping.prefix_compare
#check IU222FO.Decode.Stopping.words_zero
#check IU222FO.Decode.Stopping.words_table
#check IU222FO.Decode.Stopping.pageD
#check IU222FO.Decode.Stopping.tally_units
#check IU222FO.Decode.Stopping.rank_totals
#check IU222FO.Decode.Stopping.normD
#check IU222FO.Decode.Stopping.norm_at
#check IU222FO.Decode.Stopping.normalD
#check IU222FO.Decode.Stopping.normalized_ae
#check IU222FO.Decode.Stopping.errorD
#check IU222FO.Decode.Stopping.normSqD
#check IU222FO.Decode.Stopping.expansion_error
#check IU222FO.Decode.Stopping.centered_bound
#check IU222FO.Decode.Stopping.sum_squares_bound
#check IU222FO.Decode.Stopping.observed_upgrade
#check IU222FO.Decode.Stopping.uniform_debit
#check IU222FO.Decode.Stopping.coldD
#check IU222FO.Decode.Stopping.cold_le
#check IU222FO.Decode.Stopping.cold_step
#check IU222FO.Decode.Stopping.coldStrainD
#check IU222FO.Decode.Stopping.cold_word
#check IU222FO.Decode.Stopping.cold_family
#check IU222FO.Decode.Stopping.riskD
#check IU222FO.Decode.Stopping.bookedD
#check IU222FO.Decode.Stopping.risk_bound
#check IU222FO.Decode.Stopping.risk_total
#check IU222FO.Decode.Stopping.risk_of_paid
#check IU222FO.Decode.Stopping.actualD
#check IU222FO.Decode.Stopping.actual_read
#check IU222FO.Decode.Stopping.actual_upper
#check IU222FO.Decode.Stopping.actual_lower
#check IU222FO.Decode.Stopping.inBandD
#check IU222FO.Decode.Stopping.val_four
#check IU222FO.Decode.Stopping.val_sixteen
#check IU222FO.Decode.Stopping.off_band
#check IU222FO.Decode.Stopping.violationD
#check IU222FO.Decode.Stopping.violation_price
#check IU222FO.Decode.Stopping.band_count
#check IU222FO.Decode.Stopping.band_tail
#check IU222FO.Decode.Stopping.installed_norm
#check IU222FO.Decode.Stopping.free_from_bands
#check IU222FO.Decode.Stopping.free_witness
#check IU222FO.Decode.Stopping.linear_integral
#check IU222FO.Decode.Stopping.adjD
#check IU222FO.Decode.Stopping.adj_bound
#check IU222FO.Decode.Stopping.discount_bound
#check IU222FO.Decode.Stopping.risk_same
#check IU222FO.Decode.Stopping.unscale
#check IU222FO.Decode.Stopping.stakeD
#check IU222FO.Decode.Stopping.stake_bound
#check IU222FO.Decode.Stopping.flat_mean
#check IU222FO.Decode.Stopping.stake_mean
#check IU222FO.Decode.Stopping.expD
#check IU222FO.Decode.Stopping.exp0
#check IU222FO.Decode.Stopping.expS
#check IU222FO.Decode.Stopping.exp_pos
#check IU222FO.Decode.Stopping.quotaD
#check IU222FO.Decode.Stopping.quota_s
#check IU222FO.Decode.Stopping.wagerD
#check IU222FO.Decode.Stopping.capitalD
#check IU222FO.Decode.Stopping.capD
#check IU222FO.Decode.Stopping.cap_step
#check IU222FO.Decode.Stopping.cap0
#check IU222FO.Decode.Stopping.capS
#check IU222FO.Decode.Stopping.stake_known
#check IU222FO.Decode.Stopping.cap_known
#check IU222FO.Decode.Stopping.cap_bound
#check IU222FO.Decode.Stopping.cap_integral_step
#check IU222FO.Decode.Stopping.crossedD
#check IU222FO.Decode.Stopping.crossed_mono
#check IU222FO.Decode.Stopping.cap_integral
#check IU222FO.Decode.Stopping.crossed_mass
#check IU222FO.Decode.Stopping.persistentD
#check IU222FO.Decode.Stopping.persistent_mass
#check IU222FO.Decode.Stopping.growsD
#check IU222FO.Decode.Stopping.gameD
#check IU222FO.Decode.Stopping.fair_game
#check IU222FO.Decode.Stopping.fitD
#check IU222FO.Decode.Stopping.fit_start
#check IU222FO.Decode.Stopping.fit_rest
#check IU222FO.Decode.Stopping.fit_small
#check IU222FO.Decode.Stopping.fit_big
#check IU222FO.Decode.Stopping.fit_reset
#check IU222FO.Decode.Stopping.fit_gain
#check IU222FO.Decode.Stopping.exp_mono
#check IU222FO.Decode.Stopping.fit_bound
#check IU222FO.Decode.Stopping.ticket_in
#check IU222FO.Decode.Stopping.active_pos
#check IU222FO.Decode.Stopping.gross_pos
#check IU222FO.Decode.Stopping.gross_start
#check IU222FO.Decode.Stopping.fitted
#check IU222FO.Decode.Stopping.exp_join
#check IU222FO.Decode.Stopping.rest_step
#check IU222FO.Decode.Stopping.account_in
#check IU222FO.Decode.Stopping.account_costs
#check IU222FO.Decode.Stopping.gross_growth
#check IU222FO.Decode.Stopping.growth_of_free
#check IU222FO.Decode.Stopping.no_free_tail
#check IU222FO.Decode.Stopping.no_obstacle
#check IU222FO.Decode.Stopping.resolution
#check IU222FO.support_of_ad
#check IU222FO.finite_slices_of_ad
#check IU222FO.printed_unordered_support_2_2_2
#check IU222FO.printed_unordered_support_decomposition
#check IU222FO.printed_singleton_essential

#print axioms IU222FO.Decode.Switch.Symmetry.safe
#print axioms IU222FO.Decode.Switch.Symmetry.edge
#print axioms IU222FO.Decode.Switch.nextObsD
#print axioms IU222FO.Decode.Switch.observation_change
#print axioms IU222FO.Decode.Switch.activeD
#print axioms IU222FO.Decode.Switch.turnD
#print axioms IU222FO.Decode.Switch.turn_info
#print axioms IU222FO.Decode.Switch.turn_obs
#print axioms IU222FO.Decode.Switch.cost_turn
#print axioms IU222FO.Decode.Switch.cell_turn
#print axioms IU222FO.Decode.Switch.branch_turn
#print axioms IU222FO.Decode.Switch.carry_score
#print axioms IU222FO.Decode.Switch.one_price
#print axioms IU222FO.Decode.Switch.dist_total
#print axioms IU222FO.Decode.Switch.control
#print axioms IU222FO.Decode.Switch.tintD
#print axioms IU222FO.Decode.Switch.delayD
#print axioms IU222FO.Decode.Switch.tint_cases
#print axioms IU222FO.Decode.Switch.different
#print axioms IU222FO.Decode.Switch.lagD
#print axioms IU222FO.Decode.Switch.gateD
#print axioms IU222FO.Decode.Switch.gate_bit
#print axioms IU222FO.Decode.Switch.gate_le
#print axioms IU222FO.Decode.Switch.tap_before
#print axioms IU222FO.Decode.Switch.gate_invol
#print axioms IU222FO.Decode.Switch.gate_agree
#print axioms IU222FO.Decode.Switch.gate_symmetry
#print axioms IU222FO.Decode.Switch.gate_lag
#print axioms IU222FO.Decode.Switch.gate_control
#print axioms IU222FO.Decode.Switch.dualBitD
#print axioms IU222FO.Decode.Switch.dualD
#print axioms IU222FO.Decode.Switch.dual_bit
#print axioms IU222FO.Decode.Switch.dual_keeps
#print axioms IU222FO.Decode.Switch.dual_invol
#print axioms IU222FO.Decode.Switch.dual_agree
#print axioms IU222FO.Decode.Switch.dual_end
#print axioms IU222FO.Decode.Switch.index_eq
#print axioms IU222FO.Decode.Switch.dual_next
#print axioms IU222FO.Decode.Switch.toggle_sign
#print axioms IU222FO.Decode.Switch.gate_chi
#print axioms IU222FO.Decode.Switch.gate_coeff
#print axioms IU222FO.Decode.Switch.leadD
#print axioms IU222FO.Decode.Switch.leading
#print axioms IU222FO.Decode.Switch.Lead.le
#print axioms IU222FO.Decode.Switch.Lead.unique
#print axioms IU222FO.Decode.Switch.dark
#print axioms IU222FO.Decode.Switch.lead_lower
#print axioms IU222FO.Decode.Switch.lead_restore
#print axioms IU222FO.Decode.Switch.sectorD
#print axioms IU222FO.Decode.Switch.sector_local
#print axioms IU222FO.Decode.Switch.route_lt
#print axioms IU222FO.Decode.Switch.channel_lead
#print axioms IU222FO.Decode.Switch.exclusive
#print axioms IU222FO.Decode.Switch.markedR
#print axioms IU222FO.Decode.Switch.dual_family
#print axioms IU222FO.Decode.Switch.landingD
#print axioms IU222FO.Decode.Switch.leavingD
#print axioms IU222FO.Decode.Switch.landing_local
#print axioms IU222FO.Decode.Switch.pack_point
#print axioms IU222FO.Decode.Switch.pack
#print axioms IU222FO.Decode.Switch.warpD
#print axioms IU222FO.Decode.Switch.compare_mass
#print axioms IU222FO.Decode.Switch.sector_bound
#print axioms IU222FO.Decode.Switch.lowD
#print axioms IU222FO.Decode.Switch.low_point
#print axioms IU222FO.Decode.Switch.md_pos
#print axioms IU222FO.Decode.Switch.coverage
#print axioms IU222FO.Decode.Switch.dual_bound
#print axioms IU222FO.Decode.Switch.toggle_le
#print axioms IU222FO.Decode.Switch.toggle_symmetry
#print axioms IU222FO.Decode.Switch.toggle_lag
#print axioms IU222FO.Decode.Switch.toggle_control
#print axioms IU222FO.Decode.Switch.mass_sub
#print axioms IU222FO.Decode.Switch.coeff_sub
#print axioms IU222FO.Decode.Switch.flip_coeff
#print axioms IU222FO.Decode.Switch.driftD
#print axioms IU222FO.Decode.Switch.pulseD
#print axioms IU222FO.Decode.Switch.drift_norm
#print axioms IU222FO.Decode.Switch.pulse_norm
#print axioms IU222FO.Decode.Switch.drift_budget
#print axioms IU222FO.Decode.Switch.pulse_budget
#print axioms IU222FO.Decode.Switch.gap
#print axioms IU222FO.Decode.Switch.recenterD
#print axioms IU222FO.Decode.Switch.recenter_zero
#print axioms IU222FO.Decode.Switch.affine_energy
#print axioms IU222FO.Decode.Switch.spread_eval
#print axioms IU222FO.Decode.Switch.variance_identity
#print axioms IU222FO.Decode.Switch.center_jump
#print axioms IU222FO.Decode.Switch.center_drifts
#print axioms IU222FO.Decode.Switch.center_pulses
#print axioms IU222FO.Decode.Switch.pair_gap
#print axioms IU222FO.Decode.Switch.nweight
#print axioms IU222FO.Decode.Switch.prodD
#print axioms IU222FO.Decode.Switch.prod0
#print axioms IU222FO.Decode.Switch.prodS
#print axioms IU222FO.Decode.Switch.normD
#print axioms IU222FO.Decode.Switch.othersD
#print axioms IU222FO.Decode.Switch.otherI
#print axioms IU222FO.Decode.Switch.disc_eq
#print axioms IU222FO.Decode.Switch.factorD
#print axioms IU222FO.Decode.Switch.xAxisD
#print axioms IU222FO.Decode.Switch.yAxisD
#print axioms IU222FO.Decode.Switch.radius_pos
#print axioms IU222FO.Decode.Switch.radius_eq
#print axioms IU222FO.Decode.Switch.prod_bound
#print axioms IU222FO.Decode.Switch.sq_mono
#print axioms IU222FO.Decode.Switch.x_pos
#print axioms IU222FO.Decode.Switch.y_pos
#print axioms IU222FO.Decode.Switch.chord_pos
#print axioms IU222FO.Decode.Switch.chord_identity
#print axioms IU222FO.Decode.Switch.δ_pos
#print axioms IU222FO.Decode.Switch.chord_unit
#print axioms IU222FO.Decode.Switch.chord_le
#print axioms IU222FO.Decode.Switch.radius_bounds
#print axioms IU222FO.Decode.Switch.chord_estimate
#print axioms IU222FO.Decode.Switch.spokeD
#print axioms IU222FO.Decode.Switch.spokeI
#print axioms IU222FO.Decode.Switch.waveD
#print axioms IU222FO.Decode.Switch.waveR
#print axioms IU222FO.Decode.Switch.wave0
#print axioms IU222FO.Decode.Switch.waveS
#print axioms IU222FO.Decode.Switch.wave_flat
#print axioms IU222FO.Decode.Switch.kernelD
#print axioms IU222FO.Decode.Switch.kernel0
#print axioms IU222FO.Decode.Switch.wave_idle
#print axioms IU222FO.Decode.Switch.wave_pair
#print axioms IU222FO.Decode.Switch.kernelS
#print axioms IU222FO.Decode.Switch.attD
#print axioms IU222FO.Decode.Switch.att_step
#print axioms IU222FO.Decode.Switch.δ_gap
#print axioms IU222FO.Decode.Switch.datumI
#print axioms IU222FO.Decode.Switch.rowI
#print axioms IU222FO.Decode.Switch.attenuation
#print axioms IU222FO.Decode.Switch.stream_kernel
#print axioms IU222FO.Decode.Switch.dot_flip
#print axioms IU222FO.Decode.Switch.diff_energy
#print axioms IU222FO.Decode.Switch.self_dist
#print axioms IU222FO.Decode.Switch.image_norm
#print axioms IU222FO.Decode.Switch.grid_size
#print axioms IU222FO.Decode.Switch.near_estimate
#print axioms IU222FO.Decode.Switch.far_estimate
#print axioms IU222FO.Decode.Switch.labelD
#print axioms IU222FO.Decode.Switch.labels
#print axioms IU222FO.Decode.Switch.bounded
#print axioms IU222FO.Decode.Switch.schwarz_n
#print axioms IU222FO.Decode.Switch.total_energy
#print axioms IU222FO.Decode.Switch.energy_bound
#print axioms IU222FO.Decode.Switch.mate_sum
#print axioms IU222FO.Decode.Switch.matched_error
#print axioms IU222FO.Decode.Switch.compositeD
#print axioms IU222FO.Decode.Switch.actual_near
#print axioms IU222FO.Decode.Switch.norm_witness
#print axioms IU222FO.Decode.Switch.dot_diff
#print axioms IU222FO.Decode.Switch.lower_total
#print axioms IU222FO.Decode.Switch.upper_total
#print axioms IU222FO.Decode.Switch.test_total
#print axioms IU222FO.Decode.Switch.actual_far
#print axioms IU222FO.Decode.Switch.separated_lower
#print axioms IU222FO.Decode.Switch.rare
#print axioms IU222FO.Decode.Switch.weight_bound
#print axioms IU222FO.Decode.Switch.large_mean
#print axioms IU222FO.Decode.Switch.small_mean
#print axioms IU222FO.Decode.Switch.deltaD
#print axioms IU222FO.Decode.Switch.delta_pos
#print axioms IU222FO.Decode.Switch.wide_mean
#print axioms IU222FO.Decode.Switch.diffD
#print axioms IU222FO.Decode.Switch.innerD
#print axioms IU222FO.Decode.Switch.spreadD
#print axioms IU222FO.Decode.Switch.width_swap
#print axioms IU222FO.Decode.Switch.costsD
#print axioms IU222FO.Decode.Switch.costs_swap
#print axioms IU222FO.Decode.Switch.bankD
#print axioms IU222FO.Decode.Switch.flickD
#print axioms IU222FO.Decode.Switch.costs_bound
#print axioms IU222FO.Decode.Switch.width_gap
#print axioms IU222FO.Decode.Switch.width_upper
#print axioms IU222FO.Decode.Switch.selector
#print axioms IU222FO.Decode.Switch.finite_approx
#print axioms IU222FO.Decode.Switch.prod_congr
#print axioms IU222FO.Decode.Switch.label_eq
#print axioms IU222FO.Decode.Switch.image_approx
#print axioms IU222FO.Decode.Switch.pass_quiet
#print axioms IU222FO.Decode.Switch.pass_broad
#print axioms IU222FO.Decode.Switch.pressure_impossible
#print axioms IU222FO.Decode.Switch.norm_pos
#print axioms IU222FO.Decode.Switch.cap_pos
#print axioms IU222FO.Decode.Switch.image_bound
#print axioms IU222FO.Decode.Switch.enough
#print axioms IU222FO.Decode.Switch.cap_enough
#print axioms IU222FO.Decode.Switch.squeeze
#print axioms IU222FO.Decode.Switch.inconsistent
#print axioms IU222FO.Decode.Switch.rare_late
#print axioms IU222FO.Decode.Switch.apartD
#print axioms IU222FO.Decode.Switch.holdsD
#print axioms IU222FO.Decode.Switch.outer_cut
#print axioms IU222FO.Decode.Switch.hold_ae
#print axioms IU222FO.Decode.Switch.broad_from
#print axioms IU222FO.Decode.Switch.broad_cut
#print axioms IU222FO.Decode.Switch.fineD
#print axioms IU222FO.Decode.Switch.settledD
#print axioms IU222FO.Decode.Switch.steadyD
#print axioms IU222FO.Decode.Switch.steady_up
#print axioms IU222FO.Decode.Switch.reach_steady
#print axioms IU222FO.Decode.Switch.bound_up
#print axioms IU222FO.Decode.Switch.scale_family
#print axioms IU222FO.Decode.Switch.laggingD
#print axioms IU222FO.Decode.Switch.anti_lag
#print axioms IU222FO.Decode.Switch.grid_family
#print axioms IU222FO.Decode.Switch.calibrate
#print axioms IU222FO.Decode.Switch.actual_soft
#print axioms IU222FO.Decode.Switch.soft_at
#print axioms IU222FO.Decode.Switch.soft_family
#print axioms IU222FO.Decode.Switch.common3
#print axioms IU222FO.Decode.Switch.bank_control
#print axioms IU222FO.Decode.Switch.simultaneous_scale
#print axioms IU222FO.Decode.Switch.soft_cut
#print axioms IU222FO.Decode.Switch.no_separation
#print axioms IU222FO.Decode.Switch.simultaneous
#print axioms IU222FO.Decode.Switch.generic_anchor
#print axioms IU222FO.Decode.Switch.joint_anchor
#print axioms IU222FO.Decode.Stopping.offD
#print axioms IU222FO.Decode.Stopping.off_le
#print axioms IU222FO.Decode.Stopping.billD
#print axioms IU222FO.Decode.Stopping.rest
#print axioms IU222FO.Decode.Stopping.rest_le
#print axioms IU222FO.Decode.Stopping.complement_charge
#print axioms IU222FO.Decode.Stopping.off_cost
#print axioms IU222FO.Decode.Stopping.bill_piece
#print axioms IU222FO.Decode.Stopping.penalty_charge
#print axioms IU222FO.Decode.Stopping.spentD
#print axioms IU222FO.Decode.Stopping.haltD
#print axioms IU222FO.Decode.Stopping.halt_le
#print axioms IU222FO.Decode.Stopping.tally_known
#print axioms IU222FO.Decode.Stopping.halt_past
#print axioms IU222FO.Decode.Stopping.stopped_bound
#print axioms IU222FO.Decode.Stopping.layers_below
#print axioms IU222FO.Decode.Stopping.reserveD
#print axioms IU222FO.Decode.Stopping.reserve_le
#print axioms IU222FO.Decode.Stopping.reserve_one
#print axioms IU222FO.Decode.Stopping.reserve_sum
#print axioms IU222FO.Decode.Stopping.stopped_total
#print axioms IU222FO.Decode.Stopping.stopped_penalty
#print axioms IU222FO.Decode.Stopping.strainD
#print axioms IU222FO.Decode.Stopping.strain_le
#print axioms IU222FO.Decode.Stopping.strain_past
#print axioms IU222FO.Decode.Stopping.penalty_formula
#print axioms IU222FO.Decode.Stopping.penalty_tail
#print axioms IU222FO.Decode.Stopping.Bank.row
#print axioms IU222FO.Decode.Stopping.Bank.sum
#print axioms IU222FO.Decode.Stopping.cappedD
#print axioms IU222FO.Decode.Stopping.tooHighD
#print axioms IU222FO.Decode.Stopping.coBoundD
#print axioms IU222FO.Decode.Stopping.block_bound
#print axioms IU222FO.Decode.Stopping.no_unbounded
#print axioms IU222FO.Decode.Stopping.controlledD
#print axioms IU222FO.Decode.Stopping.control_ae
#print axioms IU222FO.Decode.Stopping.grid_strain
#print axioms IU222FO.Decode.Stopping.grid_observed
#print axioms IU222FO.Decode.Stopping.grid_penalty
#print axioms IU222FO.Decode.Stopping.penalty_ae
#print axioms IU222FO.Decode.Stopping.pricedD
#print axioms IU222FO.Decode.Stopping.price_cap
#print axioms IU222FO.Decode.Stopping.tally_cast
#print axioms IU222FO.Decode.Stopping.sum_one
#print axioms IU222FO.Decode.Stopping.cover_tally
#print axioms IU222FO.Decode.Stopping.other_word
#print axioms IU222FO.Decode.Stopping.costsD
#print axioms IU222FO.Decode.Stopping.costs_cap
#print axioms IU222FO.Decode.Stopping.pickedD
#print axioms IU222FO.Decode.Stopping.guideD
#print axioms IU222FO.Decode.Stopping.guide_range
#print axioms IU222FO.Decode.Stopping.guide_known
#print axioms IU222FO.Decode.Stopping.three_labels
#print axioms IU222FO.Decode.Stopping.guide_at
#print axioms IU222FO.Decode.Stopping.tracked_cap
#print axioms IU222FO.Decode.Stopping.debit_bound
#print axioms IU222FO.Decode.Stopping.debit_capped
#print axioms IU222FO.Decode.Stopping.Bundle.sum
#print axioms IU222FO.Decode.Stopping.Bundle.bank
#print axioms IU222FO.Decode.Stopping.bundle_strain
#print axioms IU222FO.Decode.Stopping.bundle_debit
#print axioms IU222FO.Decode.Stopping.bundle_due
#print axioms IU222FO.Decode.Stopping.cappedBundleD
#print axioms IU222FO.Decode.Stopping.dueBundleD
#print axioms IU222FO.Decode.Stopping.simultaneous_penalty
#print axioms IU222FO.Decode.Stopping.reliableD
#print axioms IU222FO.Decode.Stopping.guide_penalty
#print axioms IU222FO.Decode.Stopping.pay
#print axioms IU222FO.Decode.Stopping.nine_val
#print axioms IU222FO.Decode.Stopping.nCube
#print axioms IU222FO.Decode.Stopping.complement_bound
#print axioms IU222FO.Decode.Stopping.cubic_arith
#print axioms IU222FO.Decode.Stopping.cubic
#print axioms IU222FO.Decode.Stopping.guide_smooth
#print axioms IU222FO.Decode.Stopping.strain_scale
#print axioms IU222FO.Decode.Stopping.penalty_scale
#print axioms IU222FO.Decode.Stopping.upgrade
#print axioms IU222FO.Decode.Stopping.all_depth_penalty
#print axioms IU222FO.Decode.Stopping.paid_at
#print axioms IU222FO.Decode.Stopping.ceiling_mono
#print axioms IU222FO.Decode.Stopping.common_penalty
#print axioms IU222FO.Decode.Stopping.joint_penalty
#print axioms IU222FO.Decode.Stopping.charged_obstacle
#print axioms IU222FO.Decode.Stopping.support_or_penalty
#print axioms IU222FO.Decode.Stopping.paletteD
#print axioms IU222FO.Decode.Stopping.palette_eq
#print axioms IU222FO.Decode.Stopping.palette_partition
#print axioms IU222FO.Decode.Stopping.wordsD
#print axioms IU222FO.Decode.Stopping.words_all
#print axioms IU222FO.Decode.Stopping.words_step
#print axioms IU222FO.Decode.Stopping.prefix_compare
#print axioms IU222FO.Decode.Stopping.words_zero
#print axioms IU222FO.Decode.Stopping.words_table
#print axioms IU222FO.Decode.Stopping.pageD
#print axioms IU222FO.Decode.Stopping.tally_units
#print axioms IU222FO.Decode.Stopping.rank_totals
#print axioms IU222FO.Decode.Stopping.normD
#print axioms IU222FO.Decode.Stopping.norm_at
#print axioms IU222FO.Decode.Stopping.normalD
#print axioms IU222FO.Decode.Stopping.normalized_ae
#print axioms IU222FO.Decode.Stopping.errorD
#print axioms IU222FO.Decode.Stopping.normSqD
#print axioms IU222FO.Decode.Stopping.expansion_error
#print axioms IU222FO.Decode.Stopping.centered_bound
#print axioms IU222FO.Decode.Stopping.sum_squares_bound
#print axioms IU222FO.Decode.Stopping.observed_upgrade
#print axioms IU222FO.Decode.Stopping.uniform_debit
#print axioms IU222FO.Decode.Stopping.coldD
#print axioms IU222FO.Decode.Stopping.cold_le
#print axioms IU222FO.Decode.Stopping.cold_step
#print axioms IU222FO.Decode.Stopping.coldStrainD
#print axioms IU222FO.Decode.Stopping.cold_word
#print axioms IU222FO.Decode.Stopping.cold_family
#print axioms IU222FO.Decode.Stopping.riskD
#print axioms IU222FO.Decode.Stopping.bookedD
#print axioms IU222FO.Decode.Stopping.risk_bound
#print axioms IU222FO.Decode.Stopping.risk_total
#print axioms IU222FO.Decode.Stopping.risk_of_paid
#print axioms IU222FO.Decode.Stopping.actualD
#print axioms IU222FO.Decode.Stopping.actual_read
#print axioms IU222FO.Decode.Stopping.actual_upper
#print axioms IU222FO.Decode.Stopping.actual_lower
#print axioms IU222FO.Decode.Stopping.inBandD
#print axioms IU222FO.Decode.Stopping.val_four
#print axioms IU222FO.Decode.Stopping.val_sixteen
#print axioms IU222FO.Decode.Stopping.off_band
#print axioms IU222FO.Decode.Stopping.violationD
#print axioms IU222FO.Decode.Stopping.violation_price
#print axioms IU222FO.Decode.Stopping.band_count
#print axioms IU222FO.Decode.Stopping.band_tail
#print axioms IU222FO.Decode.Stopping.installed_norm
#print axioms IU222FO.Decode.Stopping.free_from_bands
#print axioms IU222FO.Decode.Stopping.free_witness
#print axioms IU222FO.Decode.Stopping.linear_integral
#print axioms IU222FO.Decode.Stopping.adjD
#print axioms IU222FO.Decode.Stopping.adj_bound
#print axioms IU222FO.Decode.Stopping.discount_bound
#print axioms IU222FO.Decode.Stopping.risk_same
#print axioms IU222FO.Decode.Stopping.unscale
#print axioms IU222FO.Decode.Stopping.stakeD
#print axioms IU222FO.Decode.Stopping.stake_bound
#print axioms IU222FO.Decode.Stopping.flat_mean
#print axioms IU222FO.Decode.Stopping.stake_mean
#print axioms IU222FO.Decode.Stopping.expD
#print axioms IU222FO.Decode.Stopping.exp0
#print axioms IU222FO.Decode.Stopping.expS
#print axioms IU222FO.Decode.Stopping.exp_pos
#print axioms IU222FO.Decode.Stopping.quotaD
#print axioms IU222FO.Decode.Stopping.quota_s
#print axioms IU222FO.Decode.Stopping.wagerD
#print axioms IU222FO.Decode.Stopping.capitalD
#print axioms IU222FO.Decode.Stopping.capD
#print axioms IU222FO.Decode.Stopping.cap_step
#print axioms IU222FO.Decode.Stopping.cap0
#print axioms IU222FO.Decode.Stopping.capS
#print axioms IU222FO.Decode.Stopping.stake_known
#print axioms IU222FO.Decode.Stopping.cap_known
#print axioms IU222FO.Decode.Stopping.cap_bound
#print axioms IU222FO.Decode.Stopping.cap_integral_step
#print axioms IU222FO.Decode.Stopping.crossedD
#print axioms IU222FO.Decode.Stopping.crossed_mono
#print axioms IU222FO.Decode.Stopping.cap_integral
#print axioms IU222FO.Decode.Stopping.crossed_mass
#print axioms IU222FO.Decode.Stopping.persistentD
#print axioms IU222FO.Decode.Stopping.persistent_mass
#print axioms IU222FO.Decode.Stopping.growsD
#print axioms IU222FO.Decode.Stopping.gameD
#print axioms IU222FO.Decode.Stopping.fair_game
#print axioms IU222FO.Decode.Stopping.fitD
#print axioms IU222FO.Decode.Stopping.fit_start
#print axioms IU222FO.Decode.Stopping.fit_rest
#print axioms IU222FO.Decode.Stopping.fit_small
#print axioms IU222FO.Decode.Stopping.fit_big
#print axioms IU222FO.Decode.Stopping.fit_reset
#print axioms IU222FO.Decode.Stopping.fit_gain
#print axioms IU222FO.Decode.Stopping.exp_mono
#print axioms IU222FO.Decode.Stopping.fit_bound
#print axioms IU222FO.Decode.Stopping.ticket_in
#print axioms IU222FO.Decode.Stopping.active_pos
#print axioms IU222FO.Decode.Stopping.gross_pos
#print axioms IU222FO.Decode.Stopping.gross_start
#print axioms IU222FO.Decode.Stopping.fitted
#print axioms IU222FO.Decode.Stopping.exp_join
#print axioms IU222FO.Decode.Stopping.rest_step
#print axioms IU222FO.Decode.Stopping.account_in
#print axioms IU222FO.Decode.Stopping.account_costs
#print axioms IU222FO.Decode.Stopping.gross_growth
#print axioms IU222FO.Decode.Stopping.growth_of_free
#print axioms IU222FO.Decode.Stopping.no_free_tail
#print axioms IU222FO.Decode.Stopping.no_obstacle
#print axioms IU222FO.Decode.Stopping.resolution
#print axioms IU222FO.support_of_ad
#print axioms IU222FO.finite_slices_of_ad
#print axioms IU222FO.printed_unordered_support_2_2_2
#print axioms IU222FO.printed_unordered_support_decomposition
#print axioms IU222FO.printed_singleton_essential

run_cmd do
  let env ← getEnv
  for (n,m) in #[ (`IU222FO.Decode.Eventual,`IU222SignedReadout),
      (`IU222FO.Decode.support_or_residue,`IU222ObstructionCore),
      (`IU222FO.Decode.matching,`IU222MatchedCodes),
      (`IU222FO.Decode.inverse_match,`IU222MatchedCodes),
      (`IU222FO.CertifiedRecoding.tLe_iff_certificates,`IU222CertifiedRecognition),
      (`IU222FO.CertifiedRecoding.borel_recode_and_recover,`IU222CertifiedBorelIndex),
      (`IU222FO.FiniteSlices,`IU222Conditional),
      (`IU222FO.Decode.conditional_variation_tail,`IU222ConditionalVariation),
      (`IU222FO.Decode.posterior_energy,`IU222PosteriorEnergy),
      (`IU222FO.Decode.eventual_of_late,`IU222LateLabels),
      (`IU222FO.Decode.obstruction_posterior,`IU222ObstructionPosterior),
      (`IU222FO.Decode.transported_reading,`IU222CarryReadings),
      (`IU222FO.Decode.CommonDistance,`IU222CommonDistance),
      (`IU222FO.Decode.all_scales,`IU222AllScales),
      (`IU222FO.Decode.squared_posterior,`IU222ProductCharge),
      (`IU222FO.Decode.common_distance,`IU222CommonBound),
      (`IU222FO.Decode.square_change,`IU222CommonBound),
      (`IU222FO.Decode.rank_transport,`IU222DigitMotion),
      (`IU222FO.Decode.move_inverse,`IU222DigitMotion),
      (`IU222FO.Decode.move_difference,`IU222DigitMotion),
      (`IU222FO.Decode.tagged_all,`IU222TaggedBound),
      (`IU222FO.Decode.actual_labels,`IU222MaskedCocycle),
      (`IU222FO.Decode.masked_trace,`IU222MaskedCocycle),
      (`IU222FO.Decode.shift_family,`IU222FreeShifts),
      (`IU222FO.Decode.shift_rises,`IU222FreeShifts),
      (`IU222FO.Decode.path_mask,`IU222MovingMask),
      (`IU222FO.Decode.fixed_table,`IU222TicketSquare),
      (`IU222FO.Decode.all_depth_read,`IU222AllDepthRead),
      (`IU222FO.Decode.three_systems,`IU222ThreeSystems),
      (`IU222FO.Decode.uniform_bound,`IU222ThreeSystems),
      (`IU222FO.Decode.durable_positive,`IU222PressureCut),
      (`IU222FO.Decode.vote_supply,`IU222VoteSupply),
      (`IU222FO.Decode.durable_vote,`IU222DurableVote),
      (`IU222FO.Decode.search_votes,`IU222SearchVotes),
      (`IU222FO.Decode.eventual_pressure,`IU222SearchVotes),
      (`IU222FO.Decode.vote_evidence_test,`IU222SearchVotes),
      (`IU222FO.Decode.Expansion.contraction,`IU222Expansion),
      (`IU222FO.Decode.Expansion.no_revelation,`IU222Expansion),
      (`IU222FO.Decode.Expansion.no_pressure,`IU222Expansion),
      (`IU222FO.Decode.Directions.direction_free,`IU222DirectionFree),
      (`IU222FO.Decode.Directions.labeling,`IU222ComponentSlots),
      (`IU222FO.Decode.Directions.joint_expense,`IU222SystemPrices),
      (`IU222FO.Decode.Directions.triple_labels,`IU222ThreeLabels),
      (`IU222FO.Decode.Directions.Triple.misses,`IU222ThreeLabels),
      (`IU222FO.Decode.Likelihood.growth,`IU222LikelihoodGrowth),
      (`IU222FO.Decode.Likelihood.parts_chain,`IU222ConsecutiveDigits),
      (`IU222FO.Decode.Likelihood.paths,`IU222LikelihoodPaths),
      (`IU222FO.Decode.Likelihood.overshoot,`IU222Overshoot),
      (`IU222FO.Decode.Likelihood.recurrent_advantage,`IU222Overshoot),
      (`IU222FO.Decode.Likelihood.neighbors,`IU222BandTail),
      (`IU222FO.Decode.Directions.classify_ball,`IU222InvariantDistance),
      (`IU222FO.Decode.Directions.straighten_from_anchor,`IU222InvariantDistance),
      (`IU222FO.Decode.Directions.straighten,`IU222StraightProfiles),
      (`IU222FO.Decode.Directions.close_cofinal,`IU222StableGrids),
      (`IU222FO.Decode.Directions.escape_all,`IU222DiffuseComponent),
      (`IU222FO.Decode.Directions.wide,`IU222UniformSeparation),
      (`IU222FO.Decode.Directions.alternative,`IU222ComponentAlternative),
      (`IU222FO.Decode.Directions.Triple.outcome,`IU222ComponentAlternative),
      (`IU222FO.Decode.Likelihood.low_of_misses,`IU222FreeResidual),
      (`IU222FO.Decode.Likelihood.residual_path,`IU222FreeResidual),
      (`IU222FO.Decode.profile_residue,`IU222TaggedResidue),
      (`IU222FO.Decode.support_or_persistent,`IU222SupportCut),
      (`IU222FO.Decode.Remaining.instance_exists,`IU222SupportCut),
      (`IU222FO.Decode.Switch.Symmetry.safe,`IU222Switching),
      (`IU222FO.Decode.Switch.Symmetry.edge,`IU222Switching),
      (`IU222FO.Decode.Switch.nextObsD,`IU222Switching),
      (`IU222FO.Decode.Switch.observation_change,`IU222Switching),
      (`IU222FO.Decode.Switch.activeD,`IU222SwitchTurn),
      (`IU222FO.Decode.Switch.turnD,`IU222SwitchTurn),
      (`IU222FO.Decode.Switch.turn_info,`IU222SwitchTurn),
      (`IU222FO.Decode.Switch.turn_obs,`IU222SwitchTurn),
      (`IU222FO.Decode.Switch.cost_turn,`IU222SwitchCharge),
      (`IU222FO.Decode.Switch.cell_turn,`IU222SwitchCell),
      (`IU222FO.Decode.Switch.branch_turn,`IU222SwitchCell),
      (`IU222FO.Decode.Switch.carry_score,`IU222SwitchScores),
      (`IU222FO.Decode.Switch.one_price,`IU222SwitchScores),
      (`IU222FO.Decode.Switch.dist_total,`IU222SwitchTotal),
      (`IU222FO.Decode.Switch.control,`IU222SwitchTotal),
      (`IU222FO.Decode.Switch.tintD,`IU222Delay),
      (`IU222FO.Decode.Switch.delayD,`IU222Delay),
      (`IU222FO.Decode.Switch.tint_cases,`IU222Delay),
      (`IU222FO.Decode.Switch.different,`IU222Delay),
      (`IU222FO.Decode.Switch.lagD,`IU222Delay),
      (`IU222FO.Decode.Switch.gateD,`IU222Delay),
      (`IU222FO.Decode.Switch.gate_bit,`IU222Delay),
      (`IU222FO.Decode.Switch.gate_le,`IU222Delay),
      (`IU222FO.Decode.Switch.tap_before,`IU222DelayAction),
      (`IU222FO.Decode.Switch.gate_invol,`IU222DelayAction),
      (`IU222FO.Decode.Switch.gate_agree,`IU222DelayAction),
      (`IU222FO.Decode.Switch.gate_symmetry,`IU222DelayAction),
      (`IU222FO.Decode.Switch.gate_lag,`IU222DelayAction),
      (`IU222FO.Decode.Switch.gate_control,`IU222DelayAction),
      (`IU222FO.Decode.Switch.dualBitD,`IU222DualGate),
      (`IU222FO.Decode.Switch.dualD,`IU222DualGate),
      (`IU222FO.Decode.Switch.dual_bit,`IU222DualGate),
      (`IU222FO.Decode.Switch.dual_keeps,`IU222DualGate),
      (`IU222FO.Decode.Switch.dual_invol,`IU222DualGate),
      (`IU222FO.Decode.Switch.dual_agree,`IU222DualGate),
      (`IU222FO.Decode.Switch.dual_end,`IU222DualGate),
      (`IU222FO.Decode.Switch.index_eq,`IU222DualStep),
      (`IU222FO.Decode.Switch.dual_next,`IU222DualStep),
      (`IU222FO.Decode.Switch.toggle_sign,`IU222DualStep),
      (`IU222FO.Decode.Switch.gate_chi,`IU222DualCharacter),
      (`IU222FO.Decode.Switch.gate_coeff,`IU222DualCharacter),
      (`IU222FO.Decode.Switch.leadD,`IU222Leading),
      (`IU222FO.Decode.Switch.leading,`IU222Leading),
      (`IU222FO.Decode.Switch.Lead.le,`IU222Leading),
      (`IU222FO.Decode.Switch.Lead.unique,`IU222Leading),
      (`IU222FO.Decode.Switch.dark,`IU222Leading),
      (`IU222FO.Decode.Switch.lead_lower,`IU222Leading),
      (`IU222FO.Decode.Switch.lead_restore,`IU222Leading),
      (`IU222FO.Decode.Switch.sectorD,`IU222Sectors),
      (`IU222FO.Decode.Switch.sector_local,`IU222Sectors),
      (`IU222FO.Decode.Switch.route_lt,`IU222Sectors),
      (`IU222FO.Decode.Switch.channel_lead,`IU222Sectors),
      (`IU222FO.Decode.Switch.exclusive,`IU222Sectors),
      (`IU222FO.Decode.Switch.markedR,`IU222SectorPack),
      (`IU222FO.Decode.Switch.dual_family,`IU222SectorPack),
      (`IU222FO.Decode.Switch.landingD,`IU222SectorPack),
      (`IU222FO.Decode.Switch.leavingD,`IU222SectorPack),
      (`IU222FO.Decode.Switch.landing_local,`IU222SectorPack),
      (`IU222FO.Decode.Switch.pack_point,`IU222SectorPack),
      (`IU222FO.Decode.Switch.pack,`IU222SectorPack),
      (`IU222FO.Decode.Switch.warpD,`IU222SectorBound),
      (`IU222FO.Decode.Switch.compare_mass,`IU222SectorBound),
      (`IU222FO.Decode.Switch.sector_bound,`IU222SectorBound),
      (`IU222FO.Decode.Switch.lowD,`IU222LowModes),
      (`IU222FO.Decode.Switch.low_point,`IU222LowModes),
      (`IU222FO.Decode.Switch.md_pos,`IU222LowModes),
      (`IU222FO.Decode.Switch.coverage,`IU222LowModes),
      (`IU222FO.Decode.Switch.dual_bound,`IU222LowModes),
      (`IU222FO.Decode.Switch.toggle_le,`IU222Toggles),
      (`IU222FO.Decode.Switch.toggle_symmetry,`IU222Toggles),
      (`IU222FO.Decode.Switch.toggle_lag,`IU222Toggles),
      (`IU222FO.Decode.Switch.toggle_control,`IU222Toggles),
      (`IU222FO.Decode.Switch.mass_sub,`IU222Toggles),
      (`IU222FO.Decode.Switch.coeff_sub,`IU222Toggles),
      (`IU222FO.Decode.Switch.flip_coeff,`IU222Toggles),
      (`IU222FO.Decode.Switch.driftD,`IU222PhysicalDefects),
      (`IU222FO.Decode.Switch.pulseD,`IU222PhysicalDefects),
      (`IU222FO.Decode.Switch.drift_norm,`IU222PhysicalDefects),
      (`IU222FO.Decode.Switch.pulse_norm,`IU222PhysicalDefects),
      (`IU222FO.Decode.Switch.drift_budget,`IU222PhysicalDefects),
      (`IU222FO.Decode.Switch.pulse_budget,`IU222PhysicalDefects),
      (`IU222FO.Decode.Switch.gap,`IU222PhysicalDefects),
      (`IU222FO.Decode.Switch.recenterD,`IU222PairVariance),
      (`IU222FO.Decode.Switch.recenter_zero,`IU222PairVariance),
      (`IU222FO.Decode.Switch.affine_energy,`IU222PairVariance),
      (`IU222FO.Decode.Switch.spread_eval,`IU222PairVariance),
      (`IU222FO.Decode.Switch.variance_identity,`IU222PairVariance),
      (`IU222FO.Decode.Switch.center_jump,`IU222PairVariance),
      (`IU222FO.Decode.Switch.center_drifts,`IU222GridGap),
      (`IU222FO.Decode.Switch.center_pulses,`IU222GridGap),
      (`IU222FO.Decode.Switch.pair_gap,`IU222GridGap),
      (`IU222FO.Decode.Switch.nweight,`IU222Disc),
      (`IU222FO.Decode.Switch.prodD,`IU222Disc),
      (`IU222FO.Decode.Switch.prod0,`IU222Disc),
      (`IU222FO.Decode.Switch.prodS,`IU222Disc),
      (`IU222FO.Decode.Switch.normD,`IU222Disc),
      (`IU222FO.Decode.Switch.othersD,`IU222Disc),
      (`IU222FO.Decode.Switch.otherI,`IU222Disc),
      (`IU222FO.Decode.Switch.disc_eq,`IU222Disc),
      (`IU222FO.Decode.Switch.factorD,`IU222Circle),
      (`IU222FO.Decode.Switch.xAxisD,`IU222Circle),
      (`IU222FO.Decode.Switch.yAxisD,`IU222Circle),
      (`IU222FO.Decode.Switch.radius_pos,`IU222Circle),
      (`IU222FO.Decode.Switch.radius_eq,`IU222Circle),
      (`IU222FO.Decode.Switch.prod_bound,`IU222Circle),
      (`IU222FO.Decode.Switch.sq_mono,`IU222Circle),
      (`IU222FO.Decode.Switch.x_pos,`IU222Circle),
      (`IU222FO.Decode.Switch.y_pos,`IU222Circle),
      (`IU222FO.Decode.Switch.chord_pos,`IU222Circle),
      (`IU222FO.Decode.Switch.chord_identity,`IU222Circle),
      (`IU222FO.Decode.Switch.δ_pos,`IU222ChordEstimate),
      (`IU222FO.Decode.Switch.chord_unit,`IU222ChordEstimate),
      (`IU222FO.Decode.Switch.chord_le,`IU222ChordEstimate),
      (`IU222FO.Decode.Switch.radius_bounds,`IU222ChordEstimate),
      (`IU222FO.Decode.Switch.chord_estimate,`IU222ChordEstimate),
      (`IU222FO.Decode.Switch.spokeD,`IU222Wave),
      (`IU222FO.Decode.Switch.spokeI,`IU222Wave),
      (`IU222FO.Decode.Switch.waveD,`IU222Wave),
      (`IU222FO.Decode.Switch.waveR,`IU222Wave),
      (`IU222FO.Decode.Switch.wave0,`IU222Wave),
      (`IU222FO.Decode.Switch.waveS,`IU222Wave),
      (`IU222FO.Decode.Switch.wave_flat,`IU222Wave),
      (`IU222FO.Decode.Switch.kernelD,`IU222WavePair),
      (`IU222FO.Decode.Switch.kernel0,`IU222WavePair),
      (`IU222FO.Decode.Switch.wave_idle,`IU222WavePair),
      (`IU222FO.Decode.Switch.wave_pair,`IU222WavePair),
      (`IU222FO.Decode.Switch.kernelS,`IU222WavePair),
      (`IU222FO.Decode.Switch.attD,`IU222Attenuation),
      (`IU222FO.Decode.Switch.att_step,`IU222Attenuation),
      (`IU222FO.Decode.Switch.δ_gap,`IU222Attenuation),
      (`IU222FO.Decode.Switch.datumI,`IU222StreamKernel),
      (`IU222FO.Decode.Switch.rowI,`IU222StreamKernel),
      (`IU222FO.Decode.Switch.attenuation,`IU222StreamKernel),
      (`IU222FO.Decode.Switch.stream_kernel,`IU222StreamKernel),
      (`IU222FO.Decode.Switch.dot_flip,`IU222ProbeBounds),
      (`IU222FO.Decode.Switch.diff_energy,`IU222ProbeBounds),
      (`IU222FO.Decode.Switch.self_dist,`IU222ProbeBounds),
      (`IU222FO.Decode.Switch.image_norm,`IU222ProbeBounds),
      (`IU222FO.Decode.Switch.grid_size,`IU222ProbeBounds),
      (`IU222FO.Decode.Switch.near_estimate,`IU222ProbeBounds),
      (`IU222FO.Decode.Switch.far_estimate,`IU222LabelImage),
      (`IU222FO.Decode.Switch.labelD,`IU222LabelImage),
      (`IU222FO.Decode.Switch.labels,`IU222LabelImage),
      (`IU222FO.Decode.Switch.bounded,`IU222LabelImage),
      (`IU222FO.Decode.Switch.schwarz_n,`IU222FamilyEnergy),
      (`IU222FO.Decode.Switch.total_energy,`IU222FamilyEnergy),
      (`IU222FO.Decode.Switch.energy_bound,`IU222FamilyEnergy),
      (`IU222FO.Decode.Switch.mate_sum,`IU222FamilyEnergy),
      (`IU222FO.Decode.Switch.matched_error,`IU222FamilyNear),
      (`IU222FO.Decode.Switch.compositeD,`IU222FamilyNear),
      (`IU222FO.Decode.Switch.actual_near,`IU222FamilyNear),
      (`IU222FO.Decode.Switch.norm_witness,`IU222FamilyTest),
      (`IU222FO.Decode.Switch.dot_diff,`IU222FamilyTest),
      (`IU222FO.Decode.Switch.lower_total,`IU222FamilyTest),
      (`IU222FO.Decode.Switch.upper_total,`IU222FamilyTest),
      (`IU222FO.Decode.Switch.test_total,`IU222FamilyTest),
      (`IU222FO.Decode.Switch.actual_far,`IU222FamilyFar),
      (`IU222FO.Decode.Switch.separated_lower,`IU222FamilyFar),
      (`IU222FO.Decode.Switch.rare,`IU222RareMean),
      (`IU222FO.Decode.Switch.weight_bound,`IU222RareMean),
      (`IU222FO.Decode.Switch.large_mean,`IU222RareMean),
      (`IU222FO.Decode.Switch.small_mean,`IU222RareSmall),
      (`IU222FO.Decode.Switch.deltaD,`IU222RareSmall),
      (`IU222FO.Decode.Switch.delta_pos,`IU222RareSmall),
      (`IU222FO.Decode.Switch.wide_mean,`IU222RareSmall),
      (`IU222FO.Decode.Switch.diffD,`IU222GridExchange),
      (`IU222FO.Decode.Switch.innerD,`IU222GridExchange),
      (`IU222FO.Decode.Switch.spreadD,`IU222GridExchange),
      (`IU222FO.Decode.Switch.width_swap,`IU222GridExchange),
      (`IU222FO.Decode.Switch.costsD,`IU222GridExchange),
      (`IU222FO.Decode.Switch.costs_swap,`IU222GridExchange),
      (`IU222FO.Decode.Switch.bankD,`IU222GridExchange),
      (`IU222FO.Decode.Switch.flickD,`IU222GridExchange),
      (`IU222FO.Decode.Switch.costs_bound,`IU222GridWidth),
      (`IU222FO.Decode.Switch.width_gap,`IU222GridWidth),
      (`IU222FO.Decode.Switch.width_upper,`IU222GridWidth),
      (`IU222FO.Decode.Switch.selector,`IU222GridApprox),
      (`IU222FO.Decode.Switch.finite_approx,`IU222GridApprox),
      (`IU222FO.Decode.Switch.prod_congr,`IU222GridImage),
      (`IU222FO.Decode.Switch.label_eq,`IU222GridImage),
      (`IU222FO.Decode.Switch.image_approx,`IU222GridImage),
      (`IU222FO.Decode.Switch.pass_quiet,`IU222GridTransfer),
      (`IU222FO.Decode.Switch.pass_broad,`IU222GridTransfer),
      (`IU222FO.Decode.Switch.pressure_impossible,`IU222GridTransfer),
      (`IU222FO.Decode.Switch.norm_pos,`IU222NoSpread),
      (`IU222FO.Decode.Switch.cap_pos,`IU222NoSpread),
      (`IU222FO.Decode.Switch.image_bound,`IU222NoSpread),
      (`IU222FO.Decode.Switch.enough,`IU222NoSpread),
      (`IU222FO.Decode.Switch.cap_enough,`IU222Contradict),
      (`IU222FO.Decode.Switch.squeeze,`IU222Contradict),
      (`IU222FO.Decode.Switch.inconsistent,`IU222Contradict),
      (`IU222FO.Decode.Switch.rare_late,`IU222Contradict),
      (`IU222FO.Decode.Switch.apartD,`IU222OuterThreshold),
      (`IU222FO.Decode.Switch.holdsD,`IU222OuterThreshold),
      (`IU222FO.Decode.Switch.outer_cut,`IU222OuterThreshold),
      (`IU222FO.Decode.Switch.hold_ae,`IU222OuterBroad),
      (`IU222FO.Decode.Switch.broad_from,`IU222OuterBroad),
      (`IU222FO.Decode.Switch.broad_cut,`IU222OuterBroad),
      (`IU222FO.Decode.Switch.fineD,`IU222Fine),
      (`IU222FO.Decode.Switch.settledD,`IU222Fine),
      (`IU222FO.Decode.Switch.steadyD,`IU222Fine),
      (`IU222FO.Decode.Switch.steady_up,`IU222Fine),
      (`IU222FO.Decode.Switch.reach_steady,`IU222ControlScale),
      (`IU222FO.Decode.Switch.bound_up,`IU222ControlScale),
      (`IU222FO.Decode.Switch.scale_family,`IU222ControlScale),
      (`IU222FO.Decode.Switch.laggingD,`IU222ControlCut),
      (`IU222FO.Decode.Switch.anti_lag,`IU222ControlCut),
      (`IU222FO.Decode.Switch.grid_family,`IU222ControlCut),
      (`IU222FO.Decode.Switch.calibrate,`IU222ControlCut),
      (`IU222FO.Decode.Switch.actual_soft,`IU222ControlSoft),
      (`IU222FO.Decode.Switch.soft_at,`IU222ControlSoft),
      (`IU222FO.Decode.Switch.soft_family,`IU222ControlSoft),
      (`IU222FO.Decode.Switch.common3,`IU222SharedScale),
      (`IU222FO.Decode.Switch.bank_control,`IU222SharedScale),
      (`IU222FO.Decode.Switch.simultaneous_scale,`IU222SharedScale),
      (`IU222FO.Decode.Switch.soft_cut,`IU222SharedScale),
      (`IU222FO.Decode.Switch.no_separation,`IU222NoSeparation),
      (`IU222FO.Decode.Switch.simultaneous,`IU222NoSeparation),
      (`IU222FO.Decode.Switch.generic_anchor,`IU222JointAnchor),
      (`IU222FO.Decode.Switch.joint_anchor,`IU222JointAnchor),
      (`IU222FO.Decode.Stopping.offD,`IU222Penalty),
      (`IU222FO.Decode.Stopping.off_le,`IU222Penalty),
      (`IU222FO.Decode.Stopping.billD,`IU222Penalty),
      (`IU222FO.Decode.Stopping.rest,`IU222Penalty),
      (`IU222FO.Decode.Stopping.rest_le,`IU222Penalty),
      (`IU222FO.Decode.Stopping.complement_charge,`IU222Penalty),
      (`IU222FO.Decode.Stopping.off_cost,`IU222PenaltyCharge),
      (`IU222FO.Decode.Stopping.bill_piece,`IU222PenaltyCharge),
      (`IU222FO.Decode.Stopping.penalty_charge,`IU222PenaltyCharge),
      (`IU222FO.Decode.Stopping.spentD,`IU222StoppingTime),
      (`IU222FO.Decode.Stopping.haltD,`IU222StoppingTime),
      (`IU222FO.Decode.Stopping.halt_le,`IU222StoppingTime),
      (`IU222FO.Decode.Stopping.tally_known,`IU222StoppingTime),
      (`IU222FO.Decode.Stopping.halt_past,`IU222StoppingTime),
      (`IU222FO.Decode.Stopping.stopped_bound,`IU222StoppedBound),
      (`IU222FO.Decode.Stopping.layers_below,`IU222StoppedBound),
      (`IU222FO.Decode.Stopping.reserveD,`IU222PenaltySum),
      (`IU222FO.Decode.Stopping.reserve_le,`IU222PenaltySum),
      (`IU222FO.Decode.Stopping.reserve_one,`IU222PenaltySum),
      (`IU222FO.Decode.Stopping.reserve_sum,`IU222PenaltySum),
      (`IU222FO.Decode.Stopping.stopped_total,`IU222StoppedPenalty),
      (`IU222FO.Decode.Stopping.stopped_penalty,`IU222StoppedPenalty),
      (`IU222FO.Decode.Stopping.strainD,`IU222PenaltyRanks),
      (`IU222FO.Decode.Stopping.strain_le,`IU222PenaltyRanks),
      (`IU222FO.Decode.Stopping.strain_past,`IU222PenaltyRanks),
      (`IU222FO.Decode.Stopping.penalty_formula,`IU222PenaltyRanks),
      (`IU222FO.Decode.Stopping.penalty_tail,`IU222PenaltyRanks),
      (`IU222FO.Decode.Stopping.Bank.row,`IU222TwoArrays),
      (`IU222FO.Decode.Stopping.Bank.sum,`IU222TwoArrays),
      (`IU222FO.Decode.Stopping.cappedD,`IU222TwoArrays),
      (`IU222FO.Decode.Stopping.tooHighD,`IU222TwoArrays),
      (`IU222FO.Decode.Stopping.coBoundD,`IU222TwoArrays),
      (`IU222FO.Decode.Stopping.block_bound,`IU222PenaltyNull),
      (`IU222FO.Decode.Stopping.no_unbounded,`IU222PenaltyNull),
      (`IU222FO.Decode.Stopping.controlledD,`IU222PenaltyAE),
      (`IU222FO.Decode.Stopping.control_ae,`IU222PenaltyAE),
      (`IU222FO.Decode.Stopping.grid_strain,`IU222PenaltyAE),
      (`IU222FO.Decode.Stopping.grid_observed,`IU222PenaltyAE),
      (`IU222FO.Decode.Stopping.grid_penalty,`IU222PenaltyAE),
      (`IU222FO.Decode.Stopping.penalty_ae,`IU222PenaltyAE),
      (`IU222FO.Decode.Stopping.pricedD,`IU222DirectionCap),
      (`IU222FO.Decode.Stopping.price_cap,`IU222DirectionCap),
      (`IU222FO.Decode.Stopping.tally_cast,`IU222CoverTally),
      (`IU222FO.Decode.Stopping.sum_one,`IU222CoverTally),
      (`IU222FO.Decode.Stopping.cover_tally,`IU222CoverTally),
      (`IU222FO.Decode.Stopping.other_word,`IU222CoverTally),
      (`IU222FO.Decode.Stopping.costsD,`IU222MaskCosts),
      (`IU222FO.Decode.Stopping.costs_cap,`IU222MaskCosts),
      (`IU222FO.Decode.Stopping.pickedD,`IU222MaskCosts),
      (`IU222FO.Decode.Stopping.guideD,`IU222ActualGuide),
      (`IU222FO.Decode.Stopping.guide_range,`IU222ActualGuide),
      (`IU222FO.Decode.Stopping.guide_known,`IU222ActualGuide),
      (`IU222FO.Decode.Stopping.three_labels,`IU222ActualGuide),
      (`IU222FO.Decode.Stopping.guide_at,`IU222ActualGuide),
      (`IU222FO.Decode.Stopping.tracked_cap,`IU222TrackedCharge),
      (`IU222FO.Decode.Stopping.debit_bound,`IU222TrackedCharge),
      (`IU222FO.Decode.Stopping.debit_capped,`IU222TrackedCharge),
      (`IU222FO.Decode.Stopping.Bundle.sum,`IU222PenaltyBank),
      (`IU222FO.Decode.Stopping.Bundle.bank,`IU222PenaltyBank),
      (`IU222FO.Decode.Stopping.bundle_strain,`IU222PenaltyBank),
      (`IU222FO.Decode.Stopping.bundle_debit,`IU222PenaltyBank),
      (`IU222FO.Decode.Stopping.bundle_due,`IU222PenaltyBank),
      (`IU222FO.Decode.Stopping.cappedBundleD,`IU222PenaltyBank),
      (`IU222FO.Decode.Stopping.dueBundleD,`IU222PenaltyBank),
      (`IU222FO.Decode.Stopping.simultaneous_penalty,`IU222PenaltyBank),
      (`IU222FO.Decode.Stopping.reliableD,`IU222GuidePenalty),
      (`IU222FO.Decode.Stopping.guide_penalty,`IU222GuidePenalty),
      (`IU222FO.Decode.Stopping.pay,`IU222GuidePenalty),
      (`IU222FO.Decode.Stopping.nine_val,`IU222CubicScale),
      (`IU222FO.Decode.Stopping.nCube,`IU222CubicScale),
      (`IU222FO.Decode.Stopping.complement_bound,`IU222CubicScale),
      (`IU222FO.Decode.Stopping.cubic_arith,`IU222CubicScale),
      (`IU222FO.Decode.Stopping.cubic,`IU222CubicScale),
      (`IU222FO.Decode.Stopping.guide_smooth,`IU222PenaltyScale),
      (`IU222FO.Decode.Stopping.strain_scale,`IU222PenaltyScale),
      (`IU222FO.Decode.Stopping.penalty_scale,`IU222PenaltyScale),
      (`IU222FO.Decode.Stopping.upgrade,`IU222FullPenalty),
      (`IU222FO.Decode.Stopping.all_depth_penalty,`IU222FullPenalty),
      (`IU222FO.Decode.Stopping.paid_at,`IU222FullPenalty),
      (`IU222FO.Decode.Stopping.ceiling_mono,`IU222CommonPenalty),
      (`IU222FO.Decode.Stopping.common_penalty,`IU222CommonPenalty),
      (`IU222FO.Decode.Stopping.joint_penalty,`IU222JointPenalty),
      (`IU222FO.Decode.Stopping.charged_obstacle,`IU222PenaltyCut),
      (`IU222FO.Decode.Stopping.support_or_penalty,`IU222PenaltyCut),
      (`IU222FO.Decode.Stopping.paletteD,`IU222Palette),
      (`IU222FO.Decode.Stopping.palette_eq,`IU222Palette),
      (`IU222FO.Decode.Stopping.palette_partition,`IU222Palette),
      (`IU222FO.Decode.Stopping.wordsD,`IU222WordSlices),
      (`IU222FO.Decode.Stopping.words_all,`IU222WordSlices),
      (`IU222FO.Decode.Stopping.words_step,`IU222WordSlices),
      (`IU222FO.Decode.Stopping.prefix_compare,`IU222WordSlices),
      (`IU222FO.Decode.Stopping.words_zero,`IU222WordSlices),
      (`IU222FO.Decode.Stopping.words_table,`IU222WordSlices),
      (`IU222FO.Decode.Stopping.pageD,`IU222RankTotals),
      (`IU222FO.Decode.Stopping.tally_units,`IU222RankTotals),
      (`IU222FO.Decode.Stopping.rank_totals,`IU222RankTotals),
      (`IU222FO.Decode.Stopping.normD,`IU222RankLaw),
      (`IU222FO.Decode.Stopping.norm_at,`IU222RankLaw),
      (`IU222FO.Decode.Stopping.normalD,`IU222RankLaw),
      (`IU222FO.Decode.Stopping.normalized_ae,`IU222RankLaw),
      (`IU222FO.Decode.Stopping.errorD,`IU222Centered),
      (`IU222FO.Decode.Stopping.normSqD,`IU222Centered),
      (`IU222FO.Decode.Stopping.expansion_error,`IU222Centered),
      (`IU222FO.Decode.Stopping.centered_bound,`IU222Centered),
      (`IU222FO.Decode.Stopping.sum_squares_bound,`IU222Centered),
      (`IU222FO.Decode.Stopping.observed_upgrade,`IU222DebitScale),
      (`IU222FO.Decode.Stopping.uniform_debit,`IU222DebitScale),
      (`IU222FO.Decode.Stopping.coldD,`IU222ColdDigits),
      (`IU222FO.Decode.Stopping.cold_le,`IU222ColdDigits),
      (`IU222FO.Decode.Stopping.cold_step,`IU222ColdDigits),
      (`IU222FO.Decode.Stopping.coldStrainD,`IU222ColdBudget),
      (`IU222FO.Decode.Stopping.cold_word,`IU222ColdBudget),
      (`IU222FO.Decode.Stopping.cold_family,`IU222ColdBudget),
      (`IU222FO.Decode.Stopping.riskD,`IU222GridRisk),
      (`IU222FO.Decode.Stopping.bookedD,`IU222GridRisk),
      (`IU222FO.Decode.Stopping.risk_bound,`IU222GridRisk),
      (`IU222FO.Decode.Stopping.risk_total,`IU222BookedRisk),
      (`IU222FO.Decode.Stopping.risk_of_paid,`IU222BookedRisk),
      (`IU222FO.Decode.Stopping.actualD,`IU222ActualRank),
      (`IU222FO.Decode.Stopping.actual_read,`IU222ActualRank),
      (`IU222FO.Decode.Stopping.actual_upper,`IU222ActualRank),
      (`IU222FO.Decode.Stopping.actual_lower,`IU222ActualRank),
      (`IU222FO.Decode.Stopping.inBandD,`IU222ActualRank),
      (`IU222FO.Decode.Stopping.val_four,`IU222BandCharge),
      (`IU222FO.Decode.Stopping.val_sixteen,`IU222BandCharge),
      (`IU222FO.Decode.Stopping.off_band,`IU222BandCharge),
      (`IU222FO.Decode.Stopping.violationD,`IU222BandCharge),
      (`IU222FO.Decode.Stopping.violation_price,`IU222BandCharge),
      (`IU222FO.Decode.Stopping.band_count,`IU222EventualBand),
      (`IU222FO.Decode.Stopping.band_tail,`IU222EventualBand),
      (`IU222FO.Decode.Stopping.installed_norm,`IU222EventualBand),
      (`IU222FO.Decode.Stopping.free_from_bands,`IU222FreeTail),
      (`IU222FO.Decode.Stopping.free_witness,`IU222FreeTail),
      (`IU222FO.Decode.Stopping.linear_integral,`IU222ForecastIntegral),
      (`IU222FO.Decode.Stopping.adjD,`IU222Discount),
      (`IU222FO.Decode.Stopping.adj_bound,`IU222Discount),
      (`IU222FO.Decode.Stopping.discount_bound,`IU222Discount),
      (`IU222FO.Decode.Stopping.risk_same,`IU222Discount),
      (`IU222FO.Decode.Stopping.unscale,`IU222Discount),
      (`IU222FO.Decode.Stopping.stakeD,`IU222AdjustedMean),
      (`IU222FO.Decode.Stopping.stake_bound,`IU222AdjustedMean),
      (`IU222FO.Decode.Stopping.flat_mean,`IU222AdjustedMean),
      (`IU222FO.Decode.Stopping.stake_mean,`IU222AdjustedMean),
      (`IU222FO.Decode.Stopping.expD,`IU222Capital),
      (`IU222FO.Decode.Stopping.exp0,`IU222Capital),
      (`IU222FO.Decode.Stopping.expS,`IU222Capital),
      (`IU222FO.Decode.Stopping.exp_pos,`IU222Capital),
      (`IU222FO.Decode.Stopping.quotaD,`IU222Capital),
      (`IU222FO.Decode.Stopping.quota_s,`IU222Capital),
      (`IU222FO.Decode.Stopping.wagerD,`IU222Capital),
      (`IU222FO.Decode.Stopping.capitalD,`IU222Capital),
      (`IU222FO.Decode.Stopping.capD,`IU222Capital),
      (`IU222FO.Decode.Stopping.cap_step,`IU222Capital),
      (`IU222FO.Decode.Stopping.cap0,`IU222Capital),
      (`IU222FO.Decode.Stopping.capS,`IU222Capital),
      (`IU222FO.Decode.Stopping.stake_known,`IU222PredictableCapital),
      (`IU222FO.Decode.Stopping.cap_known,`IU222PredictableCapital),
      (`IU222FO.Decode.Stopping.cap_bound,`IU222PredictableCapital),
      (`IU222FO.Decode.Stopping.cap_integral_step,`IU222PredictableCapital),
      (`IU222FO.Decode.Stopping.crossedD,`IU222CapitalBound),
      (`IU222FO.Decode.Stopping.crossed_mono,`IU222CapitalBound),
      (`IU222FO.Decode.Stopping.cap_integral,`IU222CapitalBound),
      (`IU222FO.Decode.Stopping.crossed_mass,`IU222CapitalBound),
      (`IU222FO.Decode.Stopping.persistentD,`IU222CapitalLaw),
      (`IU222FO.Decode.Stopping.persistent_mass,`IU222CapitalLaw),
      (`IU222FO.Decode.Stopping.growsD,`IU222CapitalLaw),
      (`IU222FO.Decode.Stopping.gameD,`IU222CapitalLaw),
      (`IU222FO.Decode.Stopping.fair_game,`IU222CapitalLaw),
      (`IU222FO.Decode.Stopping.fitD,`IU222ReserveFit),
      (`IU222FO.Decode.Stopping.fit_start,`IU222ReserveFit),
      (`IU222FO.Decode.Stopping.fit_rest,`IU222ReserveFit),
      (`IU222FO.Decode.Stopping.fit_small,`IU222ReserveFit),
      (`IU222FO.Decode.Stopping.fit_big,`IU222ReserveFit),
      (`IU222FO.Decode.Stopping.fit_reset,`IU222ReserveFit),
      (`IU222FO.Decode.Stopping.fit_gain,`IU222ReserveUpdate),
      (`IU222FO.Decode.Stopping.exp_mono,`IU222ReserveBound),
      (`IU222FO.Decode.Stopping.fit_bound,`IU222ReserveBound),
      (`IU222FO.Decode.Stopping.ticket_in,`IU222GrossPath),
      (`IU222FO.Decode.Stopping.active_pos,`IU222GrossPath),
      (`IU222FO.Decode.Stopping.gross_pos,`IU222GrossPath),
      (`IU222FO.Decode.Stopping.gross_start,`IU222GrossPath),
      (`IU222FO.Decode.Stopping.fitted,`IU222GrossPath),
      (`IU222FO.Decode.Stopping.exp_join,`IU222LikelihoodAccount),
      (`IU222FO.Decode.Stopping.rest_step,`IU222LikelihoodAccount),
      (`IU222FO.Decode.Stopping.account_in,`IU222LikelihoodAccount),
      (`IU222FO.Decode.Stopping.account_costs,`IU222LikelihoodAccount),
      (`IU222FO.Decode.Stopping.gross_growth,`IU222LikelihoodAccount),
      (`IU222FO.Decode.Stopping.growth_of_free,`IU222NoFreeTail),
      (`IU222FO.Decode.Stopping.no_free_tail,`IU222NoFreeTail),
      (`IU222FO.Decode.Stopping.no_obstacle,`IU222NoFreeTail),
      (`IU222FO.Decode.Stopping.resolution,`IU222NoFreeTail),
      (`IU222FO.support_of_ad,`IU222Printed),
      (`IU222FO.finite_slices_of_ad,`IU222Printed),
      (`IU222FO.printed_unordered_support_2_2_2,`IU222Printed),
      (`IU222FO.printed_unordered_support_decomposition,`IU222Printed),
      (`IU222FO.printed_singleton_essential,`IU222Printed) ] do
    let some i := env.getModuleIdxFor? n | throwError "missing {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "wrong origin for {n}"
    IO.println s!"ORIGIN {n} {m}"
  let mut count := 0
  for m in #[`IU222Switching,
      `IU222SwitchTurn,
      `IU222SwitchCharge,
      `IU222SwitchCell,
      `IU222SwitchScores,
      `IU222SwitchTotal,
      `IU222Delay,
      `IU222DelayAction,
      `IU222DualGate,
      `IU222DualStep,
      `IU222DualCharacter,
      `IU222Leading,
      `IU222Sectors,
      `IU222SectorPack,
      `IU222SectorBound,
      `IU222LowModes,
      `IU222Toggles,
      `IU222PhysicalDefects,
      `IU222PairVariance,
      `IU222GridGap,
      `IU222Disc,
      `IU222Circle,
      `IU222ChordEstimate,
      `IU222Wave,
      `IU222WavePair,
      `IU222Attenuation,
      `IU222StreamKernel,
      `IU222ProbeBounds,
      `IU222LabelImage,
      `IU222FamilyEnergy,
      `IU222FamilyNear,
      `IU222FamilyTest,
      `IU222FamilyFar,
      `IU222RareMean,
      `IU222RareSmall,
      `IU222GridExchange,
      `IU222GridWidth,
      `IU222GridApprox,
      `IU222GridImage,
      `IU222GridTransfer,
      `IU222NoSpread,
      `IU222Contradict,
      `IU222OuterThreshold,
      `IU222OuterBroad,
      `IU222Fine,
      `IU222ControlScale,
      `IU222ControlCut,
      `IU222ControlSoft,
      `IU222SharedScale,
      `IU222NoSeparation,
      `IU222JointAnchor,
      `IU222Penalty,
      `IU222PenaltyCharge,
      `IU222StoppingTime,
      `IU222StoppedBound,
      `IU222PenaltySum,
      `IU222StoppedPenalty,
      `IU222PenaltyRanks,
      `IU222TwoArrays,
      `IU222PenaltyNull,
      `IU222PenaltyAE,
      `IU222DirectionCap,
      `IU222CoverTally,
      `IU222MaskCosts,
      `IU222ActualGuide,
      `IU222TrackedCharge,
      `IU222PenaltyBank,
      `IU222GuidePenalty,
      `IU222CubicScale,
      `IU222PenaltyScale,
      `IU222FullPenalty,
      `IU222CommonPenalty,
      `IU222JointPenalty,
      `IU222PenaltyCut,
      `IU222Palette,
      `IU222WordSlices,
      `IU222RankTotals,
      `IU222RankLaw,
      `IU222Centered,
      `IU222DebitScale,
      `IU222ColdDigits,
      `IU222ColdBudget,
      `IU222GridRisk,
      `IU222BookedRisk,
      `IU222ActualRank,
      `IU222BandCharge,
      `IU222EventualBand,
      `IU222FreeTail,
      `IU222ForecastIntegral,
      `IU222Discount,
      `IU222AdjustedMean,
      `IU222Capital,
      `IU222PredictableCapital,
      `IU222CapitalBound,
      `IU222CapitalLaw,
      `IU222ReserveFit,
      `IU222ReserveUpdate,
      `IU222ReserveBound,
      `IU222GrossPath,
      `IU222LikelihoodAccount,
      `IU222NoFreeTail,
      `IU222Printed] do
    let some i := env.header.moduleNames.findIdx? (· == m) | throwError "module missing {m}"
    let cs := env.header.moduleData[i]!.constants
    for c in cs do
      let axs ← collectAxioms c.name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unexpected dependency {ax} in {c.name}"
      IO.println s!"AXIOMS {c.name} {axs}"
    count := count + cs.size
    IO.println s!"MODULE {m} {cs.size} declarations standard only"
  IO.println s!"TOTAL {count} declarations standard only"
