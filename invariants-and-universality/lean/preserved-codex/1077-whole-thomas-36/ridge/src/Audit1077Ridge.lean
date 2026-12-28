import IU1077SeedProtected
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Filling.Eligible
#print IU1077.Cap.Filling.PowerStop
#print IU1077.Cap.Filling.testWord
#print IU1077.Cap.Filling.PrimeAxes
#print IU1077.Spin
#print IU1077.Alphabet.axisGroup
#print IU1077.Alphabet.wheel
#print IU1077.Alphabet.FourPoint
#print IU1077.Alphabet.Detour
#print IU1077.Alphabet.Projects
#print IU1077.Alphabet.Bridge
#print IU1077.Alphabet.Bends
#check @IU1077.Alphabet.corridor
#print axioms IU1077.Alphabet.corridor
#check @IU1077.Alphabet.terrain
#print axioms IU1077.Alphabet.terrain
#check @IU1077.Alphabet.pack
#print axioms IU1077.Alphabet.pack
#check @IU1077.Alphabet.length_mul
#print axioms IU1077.Alphabet.length_mul
#check @IU1077.Alphabet.length_pow
#print axioms IU1077.Alphabet.length_pow
#check @IU1077.Alphabet.escapes
#print axioms IU1077.Alphabet.escapes
#check @IU1077.Alphabet.commuting_pack
#print axioms IU1077.Alphabet.commuting_pack
#check @IU1077.Alphabet.parallel_rays
#print axioms IU1077.Alphabet.parallel_rays
#check @IU1077.Alphabet.along_infinite
#print axioms IU1077.Alphabet.along_infinite
#check @IU1077.Alphabet.translation
#print axioms IU1077.Alphabet.translation
#check @IU1077.Alphabet.axis_index
#print axioms IU1077.Alphabet.axis_index
#check @IU1077.Cap.Filling.inf_zpower
#print axioms IU1077.Cap.Filling.inf_zpower
#check @IU1077.Cap.Filling.inf_member
#print axioms IU1077.Cap.Filling.inf_member
#check @IU1077.Cap.Filling.primitive_regular
#print axioms IU1077.Cap.Filling.primitive_regular
#check @IU1077.Cap.Filling.axis_cyclic
#print axioms IU1077.Cap.Filling.axis_cyclic
#check @IU1077.Cap.Filling.primitive
#print axioms IU1077.Cap.Filling.primitive
#check @IU1077.Cap.Filling.equal_axis
#print axioms IU1077.Cap.Filling.equal_axis
#check @IU1077.Cap.Filling.conjugate_axis
#print axioms IU1077.Cap.Filling.conjugate_axis
#check @IU1077.Cap.Filling.no_invert
#print axioms IU1077.Cap.Filling.no_invert
#check @IU1077.Cap.Filling.no_cross
#print axioms IU1077.Cap.Filling.no_cross
#check @IU1077.Alphabet.length_translate
#print axioms IU1077.Alphabet.length_translate
#check @IU1077.Alphabet.pow_gap
#print axioms IU1077.Alphabet.pow_gap
#check @IU1077.Alphabet.translation_at
#print axioms IU1077.Alphabet.translation_at
#check @IU1077.Alphabet.min_move
#print axioms IU1077.Alphabet.min_move
#check @IU1077.Alphabet.move_twice
#print axioms IU1077.Alphabet.move_twice
#check @IU1077.Alphabet.power_increment
#print axioms IU1077.Alphabet.power_increment
#check @IU1077.Alphabet.no_backtrack
#print axioms IU1077.Alphabet.no_backtrack
#check @IU1077.Alphabet.power_lipschitz
#print axioms IU1077.Alphabet.power_lipschitz
#check @IU1077.Alphabet.near_multiple
#print axioms IU1077.Alphabet.near_multiple
#check @IU1077.Alphabet.linear_axis
#print axioms IU1077.Alphabet.linear_axis
#check @IU1077.Alphabet.inv_length
#print axioms IU1077.Alphabet.inv_length
#check @IU1077.Alphabet.opposite_linear
#print axioms IU1077.Alphabet.opposite_linear
#check @IU1077.Alphabet.pos_sample
#print axioms IU1077.Alphabet.pos_sample
#check @IU1077.Alphabet.axis_sample
#print axioms IU1077.Alphabet.axis_sample
#check @IU1077.Alphabet.has_closest
#print axioms IU1077.Alphabet.has_closest
#check @IU1077.Alphabet.gate_mul
#print axioms IU1077.Alphabet.gate_mul
#check @IU1077.Alphabet.power_gate
#print axioms IU1077.Alphabet.power_gate
#check @IU1077.Alphabet.projection_gap
#print axioms IU1077.Alphabet.projection_gap
#check @IU1077.Alphabet.displacement
#print axioms IU1077.Alphabet.displacement
#check @IU1077.Alphabet.matching_marks
#print axioms IU1077.Alphabet.matching_marks
#check @IU1077.Spin.part
#print axioms IU1077.Spin.part
#check @IU1077.Spin.included
#print axioms IU1077.Spin.included
#check @IU1077.Spin.outside
#print axioms IU1077.Spin.outside
#check @IU1077.Spin.nearby
#print axioms IU1077.Spin.nearby
#check @IU1077.Spin.near_visible
#print axioms IU1077.Spin.near_visible
#check @IU1077.Spin.inside
#print axioms IU1077.Spin.inside
#check @IU1077.Spin.near_le
#print axioms IU1077.Spin.near_le
#check @IU1077.Spin.moved
#print axioms IU1077.Spin.moved
#check @IU1077.Spin.shift_out
#print axioms IU1077.Spin.shift_out
#check @IU1077.Spin.shift_vis
#print axioms IU1077.Spin.shift_vis
#check @IU1077.Spin.shift_diff
#print axioms IU1077.Spin.shift_diff
#check @IU1077.Spin.old_mul
#print axioms IU1077.Spin.old_mul
#check @IU1077.Spin.new_mul
#print axioms IU1077.Spin.new_mul
#check @IU1077.Spin.reduced_word
#print axioms IU1077.Spin.reduced_word
#check @IU1077.Spin.head_visible
#print axioms IU1077.Spin.head_visible
#check @IU1077.Spin.neighbor
#print axioms IU1077.Spin.neighbor
#check @IU1077.Spin.push_far
#print axioms IU1077.Spin.push_far
#check @IU1077.Spin.pivot
#print axioms IU1077.Spin.pivot
#check @IU1077.Spin.preserve_wide
#print axioms IU1077.Spin.preserve_wide
#check @IU1077.Spin.across
#print axioms IU1077.Spin.across
#check @IU1077.Spin.retreat
#print axioms IU1077.Spin.retreat
#check @IU1077.Spin.external
#print axioms IU1077.Spin.external
#check @IU1077.Spin.field_stable
#print axioms IU1077.Spin.field_stable
#check @IU1077.Spin.base_field
#print axioms IU1077.Spin.base_field
#check @IU1077.Spin.field_one
#print axioms IU1077.Spin.field_one
#check @IU1077.Spin.field_succ
#print axioms IU1077.Spin.field_succ
#check @IU1077.Spin.next_field
#print axioms IU1077.Spin.next_field
#check @IU1077.Spin.wind_mono
#print axioms IU1077.Spin.wind_mono
#check @IU1077.Spin.wind_control
#print axioms IU1077.Spin.wind_control
#check @IU1077.Spin.absorbs
#print axioms IU1077.Spin.absorbs
#check @IU1077.Spin.kernel_wide
#print axioms IU1077.Spin.kernel_wide
#check @IU1077.Spin.kernel_displacement
#print axioms IU1077.Spin.kernel_displacement
#check @IU1077.Alphabet.based_track
#print axioms IU1077.Alphabet.based_track
#check @IU1077.Alphabet.track_shift
#print axioms IU1077.Alphabet.track_shift
#check @IU1077.Alphabet.track_move
#print axioms IU1077.Alphabet.track_move
#check @IU1077.Alphabet.foot_left
#print axioms IU1077.Alphabet.foot_left
#check @IU1077.Alphabet.foot_same
#print axioms IU1077.Alphabet.foot_same
#check @IU1077.Alphabet.foot_on
#print axioms IU1077.Alphabet.foot_on
#check @IU1077.Alphabet.foot_base
#print axioms IU1077.Alphabet.foot_base
#check @IU1077.Alphabet.proj_left
#print axioms IU1077.Alphabet.proj_left
#check @IU1077.Alphabet.foot_origin
#print axioms IU1077.Alphabet.foot_origin
#check @IU1077.Alphabet.left_origin
#print axioms IU1077.Alphabet.left_origin
#check @IU1077.Alphabet.length_turn
#print axioms IU1077.Alphabet.length_turn
#check @IU1077.Alphabet.projecting
#print axioms IU1077.Alphabet.projecting
#check @IU1077.Alphabet.projection_bound
#print axioms IU1077.Alphabet.projection_bound
#check @IU1077.Alphabet.shared_power
#print axioms IU1077.Alphabet.shared_power
#check @IU1077.Cap.Filling.separated_tracks
#print axioms IU1077.Cap.Filling.separated_tracks
#check @IU1077.Cap.Filling.closer_track
#print axioms IU1077.Cap.Filling.closer_track
#check @IU1077.Cap.Filling.behrstock
#print axioms IU1077.Cap.Filling.behrstock
#check @IU1077.Alphabet.wheel_left
#print axioms IU1077.Alphabet.wheel_left
#check @IU1077.Alphabet.wheel_same
#print axioms IU1077.Alphabet.wheel_same
#check @IU1077.Alphabet.wheel_track
#print axioms IU1077.Alphabet.wheel_track
#check @IU1077.Alphabet.wheel_shift
#print axioms IU1077.Alphabet.wheel_shift
#check @IU1077.Alphabet.wheel_large
#print axioms IU1077.Alphabet.wheel_large
#check @IU1077.Cap.Filling.local_spinning
#print axioms IU1077.Cap.Filling.local_spinning
#check @IU1077.Cap.Filling.kernel_long
#print axioms IU1077.Cap.Filling.kernel_long
#check @IU1077.Cap.Filling.large_systole
#print axioms IU1077.Cap.Filling.large_systole
#check @IU1077.Cap.Filling.next_kernel
#print axioms IU1077.Cap.Filling.next_kernel
#check @IU1077.Cap.Filling.projection_length
#print axioms IU1077.Cap.Filling.projection_length
#check @IU1077.Cap.Filling.protected_power
#print axioms IU1077.Cap.Filling.protected_power
#check @IU1077.Cap.Filling.prime_order
#print axioms IU1077.Cap.Filling.prime_order
#check @IU1077.Cap.Filling.eventual_prime
#print axioms IU1077.Cap.Filling.eventual_prime
#check @IU1077.Spin.at_launch
#print axioms IU1077.Spin.at_launch
#check @IU1077.Spin.reverse_start
#print axioms IU1077.Spin.reverse_start
#check @IU1077.Spin.flight
#print axioms IU1077.Spin.flight
#check @IU1077.Cap.Filling.wheel_origin
#print axioms IU1077.Cap.Filling.wheel_origin
#check @IU1077.Cap.Filling.wheel_identifies
#print axioms IU1077.Cap.Filling.wheel_identifies
#check @IU1077.Cap.Filling.off_axis
#print axioms IU1077.Cap.Filling.off_axis
#check @IU1077.Cap.Filling.transverse
#print axioms IU1077.Cap.Filling.transverse
#check @IU1077.Cap.Filling.launch_transverse
#print axioms IU1077.Cap.Filling.launch_transverse
#check @IU1077.Cap.Filling.survives_powers
#print axioms IU1077.Cap.Filling.survives_powers
#check @IU1077.Cap.Filling.infinite_fills
#print axioms IU1077.Cap.Filling.infinite_fills
#check @IU1077.Cap.Filling.power_radius
#print axioms IU1077.Cap.Filling.power_radius
#check @IU1077.Cap.Filling.seed_power_radius
#print axioms IU1077.Cap.Filling.seed_power_radius
#check @IU1077.Spin.cut_step
#print axioms IU1077.Spin.cut_step
#check @IU1077.Spin.cut_kernel
#print axioms IU1077.Spin.cut_kernel
#check @IU1077.Alphabet.long_track
#print axioms IU1077.Alphabet.long_track
#check @IU1077.Alphabet.gates_compare
#print axioms IU1077.Alphabet.gates_compare
#check @IU1077.Alphabet.displace_pair
#print axioms IU1077.Alphabet.displace_pair
#check @IU1077.Alphabet.shortcut
#print axioms IU1077.Alphabet.shortcut
#check @IU1077.Cap.Filling.capture
#print axioms IU1077.Cap.Filling.capture
#check @IU1077.Cap.Filling.fixes_track
#print axioms IU1077.Cap.Filling.fixes_track
#check @IU1077.Alphabet.least_conjugate
#print axioms IU1077.Alphabet.least_conjugate
#check @IU1077.Alphabet.order_transfer
#print axioms IU1077.Alphabet.order_transfer
#check @IU1077.Cap.Filling.in_kernel
#print axioms IU1077.Cap.Filling.in_kernel
#check @IU1077.Cap.Filling.lift_torsion
#print axioms IU1077.Cap.Filling.lift_torsion
#check @IU1077.Alphabet.least_coset
#print axioms IU1077.Alphabet.least_coset
#check @IU1077.Alphabet.coset_gate
#print axioms IU1077.Alphabet.coset_gate
#check @IU1077.Alphabet.optimal_projection
#print axioms IU1077.Alphabet.optimal_projection
#check @IU1077.Cap.Filling.close_base
#print axioms IU1077.Cap.Filling.close_base
#check @IU1077.Cap.Filling.separate_sides
#print axioms IU1077.Cap.Filling.separate_sides
#check @IU1077.Spin.short_rectangle
#print axioms IU1077.Spin.short_rectangle
#check @IU1077.Alphabet.on_coset
#print axioms IU1077.Alphabet.on_coset
#check @IU1077.Alphabet.best_side
#print axioms IU1077.Alphabet.best_side
#check @IU1077.Alphabet.best_side'
#print axioms IU1077.Alphabet.best_side'
#check @IU1077.Cap.Filling.no_short_turn
#print axioms IU1077.Cap.Filling.no_short_turn
#check @IU1077.Cap.Filling.central_lift
#print axioms IU1077.Cap.Filling.central_lift
#check @IU1077.Cap.Filling.eventually_central
#print axioms IU1077.Cap.Filling.eventually_central
#check @IU1077.Alphabet.close_self
#print axioms IU1077.Alphabet.close_self
#check @IU1077.Alphabet.bridge_self
#print axioms IU1077.Alphabet.bridge_self
#check @IU1077.Alphabet.close_shift
#print axioms IU1077.Alphabet.close_shift
#check @IU1077.Alphabet.bridge_shift
#print axioms IU1077.Alphabet.bridge_shift
#check @IU1077.Alphabet.cut_below
#print axioms IU1077.Alphabet.cut_below
#check @IU1077.Alphabet.side_cut
#print axioms IU1077.Alphabet.side_cut
#check @IU1077.Cap.Filling.rotate_bridge
#print axioms IU1077.Cap.Filling.rotate_bridge
#check @IU1077.Alphabet.split_bend
#print axioms IU1077.Alphabet.split_bend
#check @IU1077.Alphabet.from_end
#print axioms IU1077.Alphabet.from_end
#check @IU1077.Alphabet.extend_bend
#print axioms IU1077.Alphabet.extend_bend
#check @IU1077.Alphabet.bend_foot
#print axioms IU1077.Alphabet.bend_foot
#check @IU1077.Alphabet.project_le
#print axioms IU1077.Alphabet.project_le
#check @IU1077.Alphabet.lift_from
#print axioms IU1077.Alphabet.lift_from
#check @IU1077.Alphabet.split_lift
#print axioms IU1077.Alphabet.split_lift
#check @IU1077.Alphabet.lift_best
#print axioms IU1077.Alphabet.lift_best
#check @IU1077.Alphabet.track_diameter
#print axioms IU1077.Alphabet.track_diameter
#check @IU1077.Alphabet.shadow
#print axioms IU1077.Alphabet.shadow
#check @IU1077.Alphabet.remote_cut
#print axioms IU1077.Alphabet.remote_cut
#check @IU1077.Alphabet.remote_shift
#print axioms IU1077.Alphabet.remote_shift
#check @IU1077.Alphabet.remote_bend
#print axioms IU1077.Alphabet.remote_bend
#check @IU1077.Alphabet.minimize_detour
#print axioms IU1077.Alphabet.minimize_detour
#check @IU1077.Alphabet.closed_hexagon
#print axioms IU1077.Alphabet.closed_hexagon
#check @IU1077.Alphabet.split_mark
#print axioms IU1077.Alphabet.split_mark
#check @IU1077.Alphabet.trim_last
#print axioms IU1077.Alphabet.trim_last
#check @IU1077.Alphabet.trim_first
#print axioms IU1077.Alphabet.trim_first
#check @IU1077.Alphabet.trim_outer
#print axioms IU1077.Alphabet.trim_outer
#check @IU1077.Alphabet.unique_long
#print axioms IU1077.Alphabet.unique_long
#check @IU1077.Alphabet.no_gap_shift
#print axioms IU1077.Alphabet.no_gap_shift
#check @IU1077.Spin.polygon_cap
#print axioms IU1077.Spin.polygon_cap
#check @IU1077.Spin.cut_between
#print axioms IU1077.Spin.cut_between
#check @IU1077.Cap.Filling.shortest_closes
#print axioms IU1077.Cap.Filling.shortest_closes
#check @IU1077.Alphabet.bends_four
#print axioms IU1077.Alphabet.bends_four
#check @IU1077.Cap.Filling.power_hyperbolic
#print axioms IU1077.Cap.Filling.power_hyperbolic
#check @IU1077.Cap.Filling.prime_axis
#print axioms IU1077.Cap.Filling.prime_axis
#check @IU1077.Cap.Filling.filled_axes
#print axioms IU1077.Cap.Filling.filled_axes
#check @IU1077.Cap.Filling.prime_commute
#print axioms IU1077.Cap.Filling.prime_commute
#check @IU1077.Cap.Filling.prime_finite
#print axioms IU1077.Cap.Filling.prime_finite
#check @IU1077.Cap.Filling.trapped_power
#print axioms IU1077.Cap.Filling.trapped_power
#check @IU1077.Cap.Filling.trapped_axis
#print axioms IU1077.Cap.Filling.trapped_axis
#check @IU1077.Cap.Filling.mixed_icc
#print axioms IU1077.Cap.Filling.mixed_icc
#check @IU1077.Cap.Filling.projected_next
#print axioms IU1077.Cap.Filling.projected_next
#check @IU1077.Cap.Filling.seed_axes
#print axioms IU1077.Cap.Filling.seed_axes
#check @IU1077.Cap.Filling.initial_fills
#print axioms IU1077.Cap.Filling.initial_fills
#check @IU1077.Cap.Filling.no_initial_stop
#print axioms IU1077.Cap.Filling.no_initial_stop
#check @IU1077.Cap.Filling.straight_fills
#print axioms IU1077.Cap.Filling.straight_fills

open Lean in
set_option maxHeartbeats 120000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077LongCorridor, `IU1077Packing, `IU1077AxisPacking, `IU1077AxisIndex, `IU1077Primitive, `IU1077NoAxisFlip, `IU1077StraightPower, `IU1077BrokenAxis, `IU1077AxisLength, `IU1077AxisPoints, `IU1077AxisGate, `IU1077ManyMarks, `IU1077Spinning, `IU1077SpinReduce, `IU1077SpinPivot, `IU1077SpinExternal, `IU1077SpinGrowth, `IU1077SpinKernel, `IU1077CosetFoot, `IU1077TrackBounds, `IU1077AxisSeparation, `IU1077PowerSpins, `IU1077GenuineSpins, `IU1077ProtectedPower, `IU1077PrimePower, `IU1077BoundedFlight, `IU1077TransverseWord, `IU1077InfinitePower, `IU1077FirstRadius, `IU1077SpinShorten, `IU1077TrackLength, `IU1077PeriodShortcut, `IU1077PeriodCapture, `IU1077LeastLift, `IU1077FillingTorsion, `IU1077LeastCoset, `IU1077SideSeparation, `IU1077ShortRectangle, `IU1077CosetMinimum, `IU1077NoShortTurn, `IU1077CentralLift, `IU1077TrackCuts, `IU1077BridgeTurn, `IU1077BendCost, `IU1077LiftDistance, `IU1077BridgeShadow, `IU1077LiftHexagon, `IU1077MarkedSplit, `IU1077TrimSides, `IU1077ShiftGaps, `IU1077OneLongSide, `IU1077HexagonCut, `IU1077BendFour, `IU1077PowerHyperbolic, `IU1077FilledAxes, `IU1077PrimeStage, `IU1077FiniteClass, `IU1077StageICC, `IU1077PrimeFilling, `IU1077SeedProtected]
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
