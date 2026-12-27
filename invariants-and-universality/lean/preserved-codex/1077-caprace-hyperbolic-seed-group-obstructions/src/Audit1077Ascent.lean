import IU1077AscentReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Printed
#print IU1077.MonsterExists
#print IU1077.KazhdanExists
#print IU1077.Cap.Development.Radial.Pt
#print IU1077.Cap.Development.Radial.va
#print IU1077.Cap.Development.Radial.vb
#print IU1077.Cap.Development.Radial.base
#print IU1077.Cap.Development.Radial.Nbr
#print IU1077.Cap.Development.Radial.Steps
#print IU1077.Cap.Development.Radial.Reach
#check @IU1077.Cap.Development.Radial.shiftA
#print axioms IU1077.Cap.Development.Radial.shiftA
#check @IU1077.Cap.Development.Radial.shiftB
#print axioms IU1077.Cap.Development.Radial.shiftB
#check @IU1077.Cap.Development.Radial.va_flip
#print axioms IU1077.Cap.Development.Radial.va_flip
#check @IU1077.Cap.Development.Radial.base_bb
#print axioms IU1077.Cap.Development.Radial.base_bb
#check @IU1077.Cap.Development.Radial.turn_pts
#print axioms IU1077.Cap.Development.Radial.turn_pts
#check @IU1077.Cap.Development.Radial.Nbr.symm
#print axioms IU1077.Cap.Development.Radial.Nbr.symm
#check @IU1077.Cap.Development.Radial.Nbr.one
#print axioms IU1077.Cap.Development.Radial.Nbr.one
#check @IU1077.Cap.Development.Radial.Steps.add
#print axioms IU1077.Cap.Development.Radial.Steps.add
#check @IU1077.Cap.Development.Radial.Steps.rev
#print axioms IU1077.Cap.Development.Radial.Steps.rev
#check @IU1077.Cap.Development.Radial.Reach.refl
#print axioms IU1077.Cap.Development.Radial.Reach.refl
#check @IU1077.Cap.Development.Radial.Reach.symm
#print axioms IU1077.Cap.Development.Radial.Reach.symm
#check @IU1077.Cap.Development.Radial.Reach.trans
#print axioms IU1077.Cap.Development.Radial.Reach.trans
#check @IU1077.Cap.Development.Radial.acrossAB
#print axioms IU1077.Cap.Development.Radial.acrossAB
#check @IU1077.Cap.Development.Radial.connectedA
#print axioms IU1077.Cap.Development.Radial.connectedA
#check @IU1077.Cap.Development.Radial.chartPt
#print axioms IU1077.Cap.Development.Radial.chartPt
#check @IU1077.Cap.Development.Radial.connected
#print axioms IU1077.Cap.Development.Radial.connected
#print IU1077.Cap.Development.Radial.gap
#print IU1077.Cap.Development.Radial.chartFlow
#print IU1077.Cap.Development.Radial.flow
#print IU1077.Cap.Development.Radial.recAt
#check @IU1077.Cap.Development.Radial.short
#print axioms IU1077.Cap.Development.Radial.short
#check @IU1077.Cap.Development.Radial.Steps.bound
#print axioms IU1077.Cap.Development.Radial.Steps.bound
#check @IU1077.Cap.Development.Radial.Nbr.bound
#print axioms IU1077.Cap.Development.Radial.Nbr.bound
#check @IU1077.Cap.Development.Radial.zero
#print axioms IU1077.Cap.Development.Radial.zero
#check @IU1077.Cap.Development.Radial.eq_zero
#print axioms IU1077.Cap.Development.Radial.eq_zero
#check @IU1077.Cap.Development.Radial.sym
#print axioms IU1077.Cap.Development.Radial.sym
#check @IU1077.Cap.Development.Radial.tri
#print axioms IU1077.Cap.Development.Radial.tri
#check @IU1077.Cap.Development.Radial.Nbr.near
#print axioms IU1077.Cap.Development.Radial.Nbr.near
#check @IU1077.Cap.Development.Radial.peel
#print axioms IU1077.Cap.Development.Radial.peel
#check @IU1077.Cap.Development.Radial.unit_edge
#print axioms IU1077.Cap.Development.Radial.unit_edge
#check @IU1077.Cap.Development.Radial.cut
#print axioms IU1077.Cap.Development.Radial.cut
#check @IU1077.Cap.Development.Radial.flow_mul
#print axioms IU1077.Cap.Development.Radial.flow_mul
#check @IU1077.Cap.Development.Radial.cf_shift
#print axioms IU1077.Cap.Development.Radial.cf_shift
#check @IU1077.Cap.Development.Radial.fA
#print axioms IU1077.Cap.Development.Radial.fA
#check @IU1077.Cap.Development.Radial.fB
#print axioms IU1077.Cap.Development.Radial.fB
#check @IU1077.Cap.Development.Radial.flow_ab
#print axioms IU1077.Cap.Development.Radial.flow_ab
#check @IU1077.Cap.Development.Radial.flow_edge
#print axioms IU1077.Cap.Development.Radial.flow_edge
#check @IU1077.Cap.Development.Radial.based
#print axioms IU1077.Cap.Development.Radial.based
#check @IU1077.Cap.Development.Radial.changeRay
#print axioms IU1077.Cap.Development.Radial.changeRay
#print IU1077.Cap.Development.Radial.Accurate
#check @IU1077.Cap.Development.Radial.Accurate.level_step
#print axioms IU1077.Cap.Development.Radial.Accurate.level_step
#check @IU1077.Cap.Development.Radial.Accurate.push
#print axioms IU1077.Cap.Development.Radial.Accurate.push
#check @IU1077.Cap.Development.Radial.Accurate.extend
#print axioms IU1077.Cap.Development.Radial.Accurate.extend
#check @IU1077.Cap.Development.Radial.accurate
#print axioms IU1077.Cap.Development.Radial.accurate
#check @IU1077.Cap.Development.Radial.up_ray
#print axioms IU1077.Cap.Development.Radial.up_ray
#check @IU1077.Cap.Development.Radial.down_ray
#print axioms IU1077.Cap.Development.Radial.down_ray
#check @IU1077.Cap.Development.Radial.flat_ray
#print axioms IU1077.Cap.Development.Radial.flat_ray
#check @IU1077.Cap.Development.Radial.radial_single
#print axioms IU1077.Cap.Development.Radial.radial_single
#check @IU1077.Cap.Development.Radial.edge_dist
#print axioms IU1077.Cap.Development.Radial.edge_dist
#check @IU1077.Cap.Development.Radial.Nbr.dist
#print axioms IU1077.Cap.Development.Radial.Nbr.dist
#check @IU1077.Cap.Development.Radial.Nbr.ne
#print axioms IU1077.Cap.Development.Radial.Nbr.ne
#check @IU1077.Cap.Development.Radial.ray_unique
#print axioms IU1077.Cap.Development.Radial.ray_unique
#print IU1077.Cap.Development.Radial.Parent
#print IU1077.Cap.Development.Radial.AtA
#check @IU1077.Cap.Development.Radial.ray_triangle
#print axioms IU1077.Cap.Development.Radial.ray_triangle
#check @IU1077.Cap.Development.Radial.Parent.clique
#print axioms IU1077.Cap.Development.Radial.Parent.clique
#check @IU1077.Cap.Development.Radial.roof
#print axioms IU1077.Cap.Development.Radial.roof
#check @IU1077.Cap.Development.Radial.flat_tip
#print axioms IU1077.Cap.Development.Radial.flat_tip
#check @IU1077.Cap.Development.Radial.noHexBA
#print axioms IU1077.Cap.Development.Radial.noHexBA
#check @IU1077.Cap.Development.Radial.hexA
#print axioms IU1077.Cap.Development.Radial.hexA
#check @IU1077.Cap.Development.Radial.noAA
#print axioms IU1077.Cap.Development.Radial.noAA
#print IU1077.Cap.Development.Radial.Drops
#check @IU1077.Cap.Development.Radial.flat_hex
#print axioms IU1077.Cap.Development.Radial.flat_hex
#check @IU1077.Cap.Development.Radial.roof_change
#print axioms IU1077.Cap.Development.Radial.roof_change
#check @IU1077.Cap.Development.Radial.first_lower
#print axioms IU1077.Cap.Development.Radial.first_lower
#check @IU1077.Cap.Development.Radial.four_shortcut
#print axioms IU1077.Cap.Development.Radial.four_shortcut
#check @IU1077.Cap.Development.Radial.no_drop_next
#print axioms IU1077.Cap.Development.Radial.no_drop_next
#check @IU1077.Cap.Development.Radial.no_drop_le
#print axioms IU1077.Cap.Development.Radial.no_drop_le
#check @IU1077.Cap.Development.Radial.no_drop_both
#print axioms IU1077.Cap.Development.Radial.no_drop_both
#check @IU1077.Cap.Development.Radial.descent
#print axioms IU1077.Cap.Development.Radial.descent
#check @IU1077.Cap.Development.Radial.lower_pair
#print axioms IU1077.Cap.Development.Radial.lower_pair
#check @IU1077.Cap.Development.Radial.parent_bound
#print axioms IU1077.Cap.Development.Radial.parent_bound
#print IU1077.Cap.Development.Radial.Slice
#check @IU1077.Cap.Development.Radial.Slice.extend
#print axioms IU1077.Cap.Development.Radial.Slice.extend
#check @IU1077.Cap.Development.Radial.Slice.step
#print axioms IU1077.Cap.Development.Radial.Slice.step
#check @IU1077.Cap.Development.Radial.slice_bound
#print axioms IU1077.Cap.Development.Radial.slice_bound
#check @IU1077.Cap.Development.Radial.approach
#print axioms IU1077.Cap.Development.Radial.approach
#check @IU1077.Cap.Development.Radial.radial_four
#print axioms IU1077.Cap.Development.Radial.radial_four
#print IU1077.Cap.Development.Radial.tr
#print IU1077.Cap.Development.Radial.orbit
#check @IU1077.Cap.Development.Radial.tr_va
#print axioms IU1077.Cap.Development.Radial.tr_va
#check @IU1077.Cap.Development.Radial.tr_vb
#print axioms IU1077.Cap.Development.Radial.tr_vb
#check @IU1077.Cap.Development.Radial.Nbr.tr
#print axioms IU1077.Cap.Development.Radial.Nbr.tr
#check @IU1077.Cap.Development.Radial.Steps.tr
#print axioms IU1077.Cap.Development.Radial.Steps.tr
#check @IU1077.Cap.Development.Radial.tr_gap
#print axioms IU1077.Cap.Development.Radial.tr_gap
#check @IU1077.Cap.Development.Radial.finite_star
#print axioms IU1077.Cap.Development.Radial.finite_star
#check @IU1077.Cap.Development.Radial.finite_ball
#print axioms IU1077.Cap.Development.Radial.finite_ball
#check @IU1077.Cap.Development.Radial.faithful
#print axioms IU1077.Cap.Development.Radial.faithful
#check @IU1077.Cap.Development.Radial.dense
#print axioms IU1077.Cap.Development.Radial.dense
#print IU1077.Cap.Development.Radial.f
#print IU1077.Cap.Development.Radial.d
#check @IU1077.Cap.Development.Radial.fs
#print axioms IU1077.Cap.Development.Radial.fs
#check @IU1077.Cap.Development.Radial.ft
#print axioms IU1077.Cap.Development.Radial.ft
#check @IU1077.Cap.Development.Radial.fl
#print axioms IU1077.Cap.Development.Radial.fl
#check @IU1077.Cap.Development.Radial.f0
#print axioms IU1077.Cap.Development.Radial.f0
#check @IU1077.Cap.Development.Radial.f4
#print axioms IU1077.Cap.Development.Radial.f4
#check @IU1077.Cap.Development.Radial.ds
#print axioms IU1077.Cap.Development.Radial.ds
#check @IU1077.Cap.Development.Radial.dt
#print axioms IU1077.Cap.Development.Radial.dt
#check @IU1077.Cap.Development.Radial.d0
#print axioms IU1077.Cap.Development.Radial.d0
#check @IU1077.Cap.Development.Radial.upper
#print axioms IU1077.Cap.Development.Radial.upper
#check @IU1077.Cap.Development.Radial.small_ball
#print axioms IU1077.Cap.Development.Radial.small_ball
#check @IU1077.Cap.Development.Radial.inverse_bound
#print axioms IU1077.Cap.Development.Radial.inverse_bound
#check @IU1077.Cap.Development.Radial.comparison
#print axioms IU1077.Cap.Development.Radial.comparison
#print IU1077.Cap.Development.Radial.On
#print IU1077.Cap.Development.Radial.Short
#print IU1077.Cap.Development.Radial.high
#print IU1077.Cap.Development.Radial.Away
#print IU1077.Cap.Development.Radial.width
#check @IU1077.Cap.Development.Radial.On.rev
#print axioms IU1077.Cap.Development.Radial.On.rev
#check @IU1077.Cap.Development.Radial.On.split
#print axioms IU1077.Cap.Development.Radial.On.split
#check @IU1077.Cap.Development.Radial.Short.rev
#print axioms IU1077.Cap.Development.Radial.Short.rev
#check @IU1077.Cap.Development.Radial.Away.rev
#print axioms IU1077.Cap.Development.Radial.Away.rev
#check @IU1077.Cap.Development.Radial.drift
#print axioms IU1077.Cap.Development.Radial.drift
#check @IU1077.Cap.Development.Radial.nearest
#print axioms IU1077.Cap.Development.Radial.nearest
#check @IU1077.Cap.Development.Radial.bridge
#print axioms IU1077.Cap.Development.Radial.bridge
#print IU1077.Cap.Development.Radial.error
#print IU1077.Cap.Development.Radial.loss
#check @IU1077.Cap.Development.Radial.stable
#print axioms IU1077.Cap.Development.Radial.stable
#check @IU1077.Cap.Development.Radial.cross_coord
#print axioms IU1077.Cap.Development.Radial.cross_coord
#check @IU1077.Cap.Development.Radial.small_step
#print axioms IU1077.Cap.Development.Radial.small_step
#check @IU1077.Cap.Development.Radial.seek
#print axioms IU1077.Cap.Development.Radial.seek
#check @IU1077.Cap.Development.Radial.recover
#print axioms IU1077.Cap.Development.Radial.recover
#print IU1077.Cap.Development.Radial.slim
#check @IU1077.Cap.Development.Radial.gate
#print axioms IU1077.Cap.Development.Radial.gate
#check @IU1077.Cap.Development.Radial.lean_left
#print axioms IU1077.Cap.Development.Radial.lean_left
#check @IU1077.Cap.Development.Radial.transfer_four
#print axioms IU1077.Cap.Development.Radial.transfer_four
#check @IU1077.Cap.Development.Radial.seed_hyperbolic
#print axioms IU1077.Cap.Development.Radial.seed_hyperbolic
#check @IU1077.Cap.Development.Radial.seed_nondegenerate
#print axioms IU1077.Cap.Development.Radial.seed_nondegenerate
#check @IU1077.Cap.Development.Radial.in_strip
#print axioms IU1077.Cap.Development.Radial.in_strip
#check @IU1077.Cap.Development.Radial.strip_card
#print axioms IU1077.Cap.Development.Radial.strip_card
#check @IU1077.Cap.Development.Radial.commute_pow_of_finite
#print axioms IU1077.Cap.Development.Radial.commute_pow_of_finite
#check @IU1077.Cap.Development.Radial.long_power
#print axioms IU1077.Cap.Development.Radial.long_power
#check @IU1077.Cap.Development.Radial.grid_inj
#print axioms IU1077.Cap.Development.Radial.grid_inj
#check @IU1077.Cap.Development.Radial.word_pow
#print axioms IU1077.Cap.Development.Radial.word_pow
#check @IU1077.Cap.Development.Radial.seed_icc
#print axioms IU1077.Cap.Development.Radial.seed_icc
#print IU1077.Graded.Parameters.Fr
#print IU1077.Graded.Parameters.centralPow
#print IU1077.Graded.Parameters.intLog
#print IU1077.Graded.Parameters.modLog
#check @IU1077.Graded.Parameters.log_spec
#print axioms IU1077.Graded.Parameters.log_spec
#check @IU1077.Graded.Parameters.cen
#print axioms IU1077.Graded.Parameters.cen
#check @IU1077.Graded.Parameters.log_mul
#print axioms IU1077.Graded.Parameters.log_mul
#check @IU1077.Graded.Parameters.log_one
#print axioms IU1077.Graded.Parameters.log_one
#check @IU1077.Graded.Parameters.log_inv
#print axioms IU1077.Graded.Parameters.log_inv
#check @IU1077.Graded.Parameters.log_pow
#print axioms IU1077.Graded.Parameters.log_pow
#check @IU1077.Graded.Parameters.log_zpow
#print axioms IU1077.Graded.Parameters.log_zpow
#check @IU1077.Graded.Parameters.log_conj
#print axioms IU1077.Graded.Parameters.log_conj
#check @IU1077.Graded.Parameters.log_over
#print axioms IU1077.Graded.Parameters.log_over
#check @IU1077.Graded.Parameters.log_pure
#print axioms IU1077.Graded.Parameters.log_pure
#check @IU1077.Graded.Parameters.log_axis
#print axioms IU1077.Graded.Parameters.log_axis
#check @IU1077.Graded.Parameters.log_kernel
#print axioms IU1077.Graded.Parameters.log_kernel
#check @IU1077.Graded.Parameters.central_free
#print axioms IU1077.Graded.Parameters.central_free
#check @IU1077.Graded.Parameters.no_relator_torsion
#print axioms IU1077.Graded.Parameters.no_relator_torsion
#check @IU1077.Graded.Parameters.lift_commute
#print axioms IU1077.Graded.Parameters.lift_commute
#check @IU1077.Graded.Parameters.only_axis
#print axioms IU1077.Graded.Parameters.only_axis
#check @IU1077.Graded.Parameters.axial_zero
#print axioms IU1077.Graded.Parameters.axial_zero
#check @IU1077.Graded.Parameters.prime_centralizer
#print axioms IU1077.Graded.Parameters.prime_centralizer
#check @IU1077.Graded.Parameters.finite_prime
#print axioms IU1077.Graded.Parameters.finite_prime
#check @IU1077.Graded.Parameters.period_normalizer
#print axioms IU1077.Graded.Parameters.period_normalizer
#print IU1077.Graded.Parameters.long_pair
#check @IU1077.Graded.Parameters.hopf_model
#print axioms IU1077.Graded.Parameters.hopf_model
#check @IU1077.Graded.Parameters.cover_free
#print axioms IU1077.Graded.Parameters.cover_free
#check @IU1077.Graded.Parameters.long_pair_of_failure
#print axioms IU1077.Graded.Parameters.long_pair_of_failure
#check @IU1077.Graded.Parameters.graded_fork
#print axioms IU1077.Graded.Parameters.graded_fork
#print IU1077.Cap.Filling.Stage
#print IU1077.Cap.Filling.origin
#print IU1077.Cap.Filling.metric
#print IU1077.Cap.Filling.PrimeFinite
#print IU1077.Cap.Filling.Eligible
#print IU1077.Cap.Filling.elementary
#print IU1077.Cap.Filling.keeps
#print IU1077.Cap.Filling.power
#print IU1077.Cap.Filling.force
#print IU1077.Cap.Filling.Reached
#check @IU1077.Cap.Filling.origin_inj
#print axioms IU1077.Cap.Filling.origin_inj
#check @IU1077.Cap.Filling.origin_dist
#print axioms IU1077.Cap.Filling.origin_dist
#check @IU1077.Cap.Filling.initial
#print axioms IU1077.Cap.Filling.initial
#check @IU1077.Cap.Filling.stage_property
#print axioms IU1077.Cap.Filling.stage_property
#check @IU1077.Cap.Filling.Reached.ready
#print axioms IU1077.Cap.Filling.Reached.ready
#check @IU1077.Cap.Filling.no_torsion_axis
#print axioms IU1077.Cap.Filling.no_torsion_axis
#check @IU1077.Cap.Filling.elementary_torsion_free
#print axioms IU1077.Cap.Filling.elementary_torsion_free
#check @IU1077.Cap.Filling.axis_rigid
#print axioms IU1077.Cap.Filling.axis_rigid
#check @IU1077.Cap.Filling.elementary_cyclic
#print axioms IU1077.Cap.Filling.elementary_cyclic
#print IU1077.Cap.Filling.PowerStop
#print IU1077.Cap.Filling.ForceStop
#print IU1077.Cap.Filling.Stops
#print IU1077.Cap.Filling.Request
#print IU1077.Cap.Filling.genList
#print IU1077.Cap.Filling.answered
#print IU1077.Cap.Filling.Taken
#print IU1077.Cap.Filling.task
#check @IU1077.Cap.Filling.answer
#print axioms IU1077.Cap.Filling.answer
#check @IU1077.Cap.Filling.run_tasks
#print axioms IU1077.Cap.Filling.run_tasks
#print IU1077.Cap.Filling.Frame
#print IU1077.Cap.Filling.Frame.marks
#print IU1077.Cap.Filling.Frame.pending
#print IU1077.Cap.Filling.nextFrame
#print IU1077.Cap.Filling.history
#print IU1077.Cap.Filling.atLevel
#print IU1077.Cap.Filling.series
#check @IU1077.Cap.Filling.Frame.small
#print axioms IU1077.Cap.Filling.Frame.small
#check @IU1077.Cap.Filling.getNext
#print axioms IU1077.Cap.Filling.getNext
#check @IU1077.Cap.Filling.advance
#print axioms IU1077.Cap.Filling.advance
#check @IU1077.Cap.Filling.carry_mono
#print axioms IU1077.Cap.Filling.carry_mono
#check @IU1077.Cap.Filling.covers
#print axioms IU1077.Cap.Filling.covers
#check @IU1077.Cap.Filling.protected_tests
#print axioms IU1077.Cap.Filling.protected_tests
#check @IU1077.Cap.Filling.stage_ok
#print axioms IU1077.Cap.Filling.stage_ok
#check @IU1077.Cap.Filling.limit_periodic
#print axioms IU1077.Cap.Filling.limit_periodic
#check @IU1077.Cap.Filling.limit_small
#print axioms IU1077.Cap.Filling.limit_small
#check @IU1077.Cap.Filling.limit_prime
#print axioms IU1077.Cap.Filling.limit_prime
#check @IU1077.Cap.Filling.limit_quasi
#print axioms IU1077.Cap.Filling.limit_quasi
#check @IU1077.Cap.Filling.filling_alternative
#print axioms IU1077.Cap.Filling.filling_alternative
#print IU1077.Cap.Filling.Listed
#check @IU1077.Cap.Filling.add_finite
#print axioms IU1077.Cap.Filling.add_finite
#check @IU1077.Cap.Filling.Reached.listed
#print axioms IU1077.Cap.Filling.Reached.listed
#check @IU1077.Cap.Filling.finite_stop
#print axioms IU1077.Cap.Filling.finite_stop
#print IU1077.Cap.Filling.testWord
#print IU1077.Cap.Filling.testRadius
#check @IU1077.Cap.Filling.first_infinite
#print axioms IU1077.Cap.Filling.first_infinite
#check @IU1077.Cap.Filling.protected_order
#print axioms IU1077.Cap.Filling.protected_order
#check @IU1077.Cap.Filling.first_filling
#print axioms IU1077.Cap.Filling.first_filling
#check @IU1077.Cap.Filling.cyclic_iff
#print axioms IU1077.Cap.Filling.cyclic_iff
#check @IU1077.Cap.Filling.forcing_domain
#print axioms IU1077.Cap.Filling.forcing_domain
#check @IU1077.finite_failure
#print axioms IU1077.finite_failure
#check @IU1077.ascent_alternative
#print axioms IU1077.ascent_alternative

open Lean in
set_option maxHeartbeats 120000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077PairedGraph, `IU1077GraphRange, `IU1077RadialDepth, `IU1077RadialLinks, `IU1077RadialShortcut, `IU1077RadialDescent, `IU1077RadialProduct, `IU1077RadialOrbit, `IU1077SeedComparison, `IU1077SeedProjection, `IU1077SeedStability, `IU1077SeedHyperbolic, `IU1077SeedStrip, `IU1077SeedICC, `IU1077PrimeLog, `IU1077PrimeSupport, `IU1077PrimeCentralizer, `IU1077PrimeObstruction, `IU1077GradedFork, `IU1077InitialFilling, `IU1077FiniteAxis, `IU1077CyclicAxis, `IU1077FillingRequests, `IU1077FillingSequence, `IU1077FillingLimit, `IU1077FiniteFilling, `IU1077FirstFilling, `IU1077AxisReadback, `IU1077AscentReadback]
  let selected : NameSet := modules.foldl (fun s n => s.insert n) {}
  let mut visited : NameSet := {}
  let mut count : Nat := 0
  for (n,_) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !selected.contains owner then continue
    visited := visited.insert owner
    let some info := env.find? n | throwError "missing declaration {n}"
    if info.type.hasFVar || info.type.hasLooseBVars || info.type.hasMVar then
      throwError "open type on {n}"
    if let some v := info.value? then
      if v.hasFVar || v.hasLooseBVars || v.hasMVar then
        throwError "open value on {n}"
    if info.isUnsafe then throwError "unsafe declaration {n}"
    if let .axiomInfo _ := info then throwError "axiom declaration {n}"
    IO.println s!"CLOSED {owner} {n}"
    let ax ← collectAxioms n
    for a in ax do
      unless allowed.contains a do throwError "unexpected axiom {a} on {n}"
    IO.println s!"AXIOMS {owner} {n} {ax}"
    count := count + 1
  for owner in modules do
    unless visited.contains owner do throwError "missing module {owner}"
  logInfo m!"Standard axiom audit passed on {count} declarations across {modules.size} modules."
