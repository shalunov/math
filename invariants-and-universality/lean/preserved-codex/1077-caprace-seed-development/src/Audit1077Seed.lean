import IU1077QuotientSize
import IU1077SeedTorsion
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.E
#print IU1077.Cap.product
#print IU1077.Cap.Seed
#print IU1077.Cap.Development.Incidence.Move
#print IU1077.Cap.Development.Incidence.Fundamental
#print IU1077.Cap.Development.Incidence.Diagram
#check @IU1077.Cap.Development.size_Q
#print axioms IU1077.Cap.Development.size_Q
#check @IU1077.Cap.Development.V.K
#print axioms IU1077.Cap.Development.V.K
#check @IU1077.Cap.Development.Edge.K
#print axioms IU1077.Cap.Development.Edge.K
#check @IU1077.Cap.Development.Edge.startInc
#print axioms IU1077.Cap.Development.Edge.startInc
#check @IU1077.Cap.Development.Edge.endInc
#print axioms IU1077.Cap.Development.Edge.endInc
#check @IU1077.Cap.Development.seed_free
#print axioms IU1077.Cap.Development.seed_free
#check @IU1077.Cap.Development.local_injective
#print axioms IU1077.Cap.Development.local_injective
#check @IU1077.Cap.Development.localImage
#print axioms IU1077.Cap.Development.localImage
#check @IU1077.Cap.Development.sendCoset_equivariant
#print axioms IU1077.Cap.Development.sendCoset_equivariant
#check @IU1077.Cap.Development.down_orbit
#print axioms IU1077.Cap.Development.down_orbit
#check @IU1077.Cap.Development.orbitCosets
#print axioms IU1077.Cap.Development.orbitCosets
#check @IU1077.Cap.Development.orbit_mk
#print axioms IU1077.Cap.Development.orbit_mk
#check @IU1077.Cap.Development.unique_deck
#print axioms IU1077.Cap.Development.unique_deck
#check @IU1077.Cap.Development.Route.paths_relations
#print axioms IU1077.Cap.Development.Route.paths_relations
#check @IU1077.Cap.Development.Route.develop
#print axioms IU1077.Cap.Development.Route.develop
#check @IU1077.Cap.Development.Route.end_develop
#print axioms IU1077.Cap.Development.Route.end_develop
#check @IU1077.Cap.Development.Route.develop_end
#print axioms IU1077.Cap.Development.Route.develop_end
#check @IU1077.Cap.Development.Route.comparison
#print axioms IU1077.Cap.Development.Route.comparison
#check @IU1077.Cap.Development.Route.equivalence
#print axioms IU1077.Cap.Development.Route.equivalence
#check @IU1077.Cap.Development.Route.realize_weight
#print axioms IU1077.Cap.Development.Route.realize_weight
#check @IU1077.Cap.Development.Incidence.corners
#print axioms IU1077.Cap.Development.Incidence.corners
#check @IU1077.Cap.Development.Incidence.common_side
#print axioms IU1077.Cap.Development.Incidence.common_side
#check @IU1077.Cap.Development.Incidence.cell_injective
#print axioms IU1077.Cap.Development.Incidence.cell_injective
#check @IU1077.Cap.Development.Incidence.encode
#print axioms IU1077.Cap.Development.Incidence.encode
#check @IU1077.Cap.Development.Incidence.trace_move
#print axioms IU1077.Cap.Development.Incidence.trace_move
#check @IU1077.Cap.Development.Incidence.connected
#print axioms IU1077.Cap.Development.Incidence.connected
#check @IU1077.Cap.Development.Incidence.contract
#print axioms IU1077.Cap.Development.Incidence.contract
#check @IU1077.Cap.Development.Incidence.same_ends
#print axioms IU1077.Cap.Development.Incidence.same_ends
#check @IU1077.Cap.Development.Incidence.face_maps
#print axioms IU1077.Cap.Development.Incidence.face_maps
#check @IU1077.Cap.Development.Incidence.equivariant
#print axioms IU1077.Cap.Development.Incidence.equivariant
#check @IU1077.Cap.Development.Incidence.stabilizer
#print axioms IU1077.Cap.Development.Incidence.stabilizer
#check @IU1077.Cap.Development.Incidence.lift_frame
#print axioms IU1077.Cap.Development.Incidence.lift_frame
#check @IU1077.Cap.Development.Incidence.covering
#print axioms IU1077.Cap.Development.Incidence.covering
#check @IU1077.Cap.Development.Incidence.lift_unique
#print axioms IU1077.Cap.Development.Incidence.lift_unique
#check @IU1077.Cap.Development.Incidence.lift_path
#print axioms IU1077.Cap.Development.Incidence.lift_path
#check @IU1077.Cap.Development.Incidence.lift_equivariant
#print axioms IU1077.Cap.Development.Incidence.lift_equivariant
#check @IU1077.Cap.Development.Incidence.lift_move
#print axioms IU1077.Cap.Development.Incidence.lift_move
#check @IU1077.Cap.Development.Incidence.lift_endpoint
#print axioms IU1077.Cap.Development.Incidence.lift_endpoint
#check @IU1077.Cap.Development.Incidence.endpoint_exists
#print axioms IU1077.Cap.Development.Incidence.endpoint_exists
#check @IU1077.Cap.Development.Incidence.loops_iff
#print axioms IU1077.Cap.Development.Incidence.loops_iff
#check @IU1077.Cap.Development.Incidence.hol_bijective
#print axioms IU1077.Cap.Development.Incidence.hol_bijective
#check @IU1077.Cap.Development.Incidence.seedIso
#print axioms IU1077.Cap.Development.Incidence.seedIso
#check @IU1077.Cap.Development.Incidence.lift_characterization
#print axioms IU1077.Cap.Development.Incidence.lift_characterization
#check @IU1077.Cap.Development.Incidence.trivial_loop
#print axioms IU1077.Cap.Development.Incidence.trivial_loop
#check @IU1077.Cap.Development.Incidence.corners_at
#print axioms IU1077.Cap.Development.Incidence.corners_at
#check @IU1077.Cap.Development.Incidence.around_segment
#print axioms IU1077.Cap.Development.Incidence.around_segment
#check @IU1077.Cap.Development.Incidence.segment_around
#print axioms IU1077.Cap.Development.Incidence.segment_around
#check @IU1077.Cap.Development.Incidence.local_angles
#print axioms IU1077.Cap.Development.Incidence.local_angles
#check @IU1077.Cap.Development.Incidence.development_girth
#print axioms IU1077.Cap.Development.Incidence.development_girth
#check @IU1077.Cap.Development.Incidence.quotient_girth
#print axioms IU1077.Cap.Development.Incidence.quotient_girth
#check @IU1077.Cap.Development.Incidence.Diagram.interior
#print axioms IU1077.Cap.Development.Incidence.Diagram.interior
#check @IU1077.Cap.Development.Incidence.Diagram.disk_bound
#print axioms IU1077.Cap.Development.Incidence.Diagram.disk_bound
#check @IU1077.Cap.Development.Incidence.Diagram.short_sector
#print axioms IU1077.Cap.Development.Incidence.Diagram.short_sector
#check @IU1077.Cap.Development.Incidence.Diagram.upstairs_area
#print axioms IU1077.Cap.Development.Incidence.Diagram.upstairs_area
#check @IU1077.Cap.Development.Incidence.Diagram.downstairs_area
#print axioms IU1077.Cap.Development.Incidence.Diagram.downstairs_area
#check @IU1077.Cap.Development.Incidence.card_first
#print axioms IU1077.Cap.Development.Incidence.card_first
#check @IU1077.Cap.Development.Incidence.card_second
#print axioms IU1077.Cap.Development.Incidence.card_second
#check @IU1077.Cap.Development.Incidence.cyclic_left
#print axioms IU1077.Cap.Development.Incidence.cyclic_left
#check @IU1077.Cap.Development.Incidence.card_third
#print axioms IU1077.Cap.Development.Incidence.card_third
#check @IU1077.Cap.Development.Incidence.vertex_counts
#print axioms IU1077.Cap.Development.Incidence.vertex_counts
#check @IU1077.Cap.Development.Incidence.edge_counts
#print axioms IU1077.Cap.Development.Incidence.edge_counts
#check @IU1077.Cap.Development.Incidence.node_count
#print axioms IU1077.Cap.Development.Incidence.node_count
#check @IU1077.Cap.Development.Incidence.side_count
#print axioms IU1077.Cap.Development.Incidence.side_count
#check @IU1077.Cap.Development.Incidence.cell_count
#print axioms IU1077.Cap.Development.Incidence.cell_count
#check @IU1077.Cap.Development.Incidence.finite_quotient
#print axioms IU1077.Cap.Development.Incidence.finite_quotient
#check @IU1077.Cap.Development.Straight.Turn.det
#print axioms IU1077.Cap.Development.Straight.Turn.det
#check @IU1077.Cap.Development.Straight.quad
#print axioms IU1077.Cap.Development.Straight.quad
#check @IU1077.Cap.Development.Straight.Sound.grow_sound
#print axioms IU1077.Cap.Development.Straight.Sound.grow_sound
#check @IU1077.Cap.Development.Straight.retrace
#print axioms IU1077.Cap.Development.Straight.retrace
#check @IU1077.Cap.Development.Straight.across
#print axioms IU1077.Cap.Development.Straight.across
#check @IU1077.Cap.Development.Straight.paired_slide
#print axioms IU1077.Cap.Development.Straight.paired_slide
#check @IU1077.Cap.Development.Straight.cross_slide
#print axioms IU1077.Cap.Development.Straight.cross_slide
#check @IU1077.Cap.Development.Straight.invariant
#print axioms IU1077.Cap.Development.Straight.invariant
#check @IU1077.Cap.Development.Straight.stride_last
#print axioms IU1077.Cap.Development.Straight.stride_last
#check @IU1077.Cap.Development.Straight.free_words
#print axioms IU1077.Cap.Development.Straight.free_words
#check @IU1077.Cap.Development.Straight.unbounded
#print axioms IU1077.Cap.Development.Straight.unbounded
#check @IU1077.Cap.Development.Straight.infinite_E
#print axioms IU1077.Cap.Development.Straight.infinite_E
#check @IU1077.Cap.Development.Straight.infinite_seed
#print axioms IU1077.Cap.Development.Straight.infinite_seed
#check @IU1077.Cap.Development.Straight.noncyclic_seed
#print axioms IU1077.Cap.Development.Straight.noncyclic_seed
#check @IU1077.Cap.Development.Straight.not_virtually_abelian
#print axioms IU1077.Cap.Development.Straight.not_virtually_abelian
#check @IU1077.Cap.Development.Straight.min_neighbor
#print axioms IU1077.Cap.Development.Straight.min_neighbor
#check @IU1077.Cap.Development.Straight.free_panel
#print axioms IU1077.Cap.Development.Straight.free_panel
#check @IU1077.Cap.Development.Straight.realize_curl
#print axioms IU1077.Cap.Development.Straight.realize_curl
#check @IU1077.Cap.Development.Straight.finite_stokes
#print axioms IU1077.Cap.Development.Straight.finite_stokes
#check @IU1077.Cap.Development.Straight.torsion_chain
#print axioms IU1077.Cap.Development.Straight.torsion_chain
#check @IU1077.Cap.Development.Straight.phase_step
#print axioms IU1077.Cap.Development.Straight.phase_step
#check @IU1077.Cap.Development.Straight.lift_periodic_curl
#print axioms IU1077.Cap.Development.Straight.lift_periodic_curl
#check @IU1077.Cap.Development.Straight.closed_lift
#print axioms IU1077.Cap.Development.Straight.closed_lift
#check @IU1077.Cap.Development.Straight.remove_seed_torsion
#print axioms IU1077.Cap.Development.Straight.remove_seed_torsion
#check @IU1077.Cap.Development.Straight.no_torsion
#print axioms IU1077.Cap.Development.Straight.no_torsion
#check @IU1077.Cap.Development.Straight.torsion_free
#print axioms IU1077.Cap.Development.Straight.torsion_free
#check @IU1077.Cap.Development.Straight.finite_injective
#print axioms IU1077.Cap.Development.Straight.finite_injective
#check @IU1077.Cap.Development.Straight.seed_properties
#print axioms IU1077.Cap.Development.Straight.seed_properties

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mods := #[`IU1077ChamberTypes, `IU1077CosetProjection, `IU1077ChartPaths, `IU1077ChartGroup, `IU1077ChartGlue, `IU1077ChartRelators, `IU1077ChartComparison, `IU1077Chambers, `IU1077EdgeMoves, `IU1077EdgeContraction, `IU1077ChamberProjection, `IU1077UniquePathLift, `IU1077HomotopyLift, `IU1077SeedMonodromy, `IU1077SeedFundamental, `IU1077LinkIncidence, `IU1077LinkTransport, `IU1077VertexAngles, `IU1077StraightTurns, `IU1077StraightLinks, `IU1077StraightStack, `IU1077StraightLayers, `IU1077StraightAdvance, `IU1077StraightMoves, `IU1077StraightAction, `IU1077StraightGaps, `IU1077StraightWords, `IU1077SeedGrowth, `IU1077StackDepth, `IU1077ChamberHeight, `IU1077HighestPanel, `IU1077FreeCochains, `IU1077FiniteStokes, `IU1077CyclicPhases, `IU1077LiftPhases, `IU1077OrbitCorrection, `IU1077SeedTorsion, `IU1077DiskAngles, `IU1077ChamberOrders, `IU1077QuotientSize]
  let targets : NameSet := mods.foldl (fun s n => s.insert n) {}
  let mut count : Nat := 0
  let mut found : NameSet := {}
  for (decl,_) in env.constants do
    let some mid := env.getModuleIdxFor? decl | continue
    let mn := env.header.moduleNames[mid.toNat]!
    if targets.contains mn then
      found := found.insert mn
      count := count + 1
      let deps ← collectAxioms decl
      for dep in deps do
        unless allowed.contains dep do
          throwError "unexpected axiom {dep} on {decl}"
      IO.println s!"AXIOMS {mn} {decl} {deps}"
  for mn in mods do
    unless found.contains mn do throwError "missing module {mn}"
  logInfo m!"Standard axiom audit passed on {count} declarations across {mods.size} modules."
