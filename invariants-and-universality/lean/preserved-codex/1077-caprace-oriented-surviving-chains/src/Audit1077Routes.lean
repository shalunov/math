import IU1077RouteReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Survivor
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.routeWord
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.routeOcc
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.unusedOcc
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Pass
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.passEnds
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.arcName
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.sortedArc
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.strokePass
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.RouteIndex
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.routeAt
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.routeLetter
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.routePass
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.routePiece
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.hasCenter
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.routeVertex
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.routeImage

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.finite_survivors
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.finite_survivors
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.paired_sites_ne
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.paired_sites_ne
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.survivor_order
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.survivor_order
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.survivor_not_reverse
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.survivor_not_reverse
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pair_orientation
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pair_orientation
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_spec
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_spec
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_chain
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_chain
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_word_unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_word_unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_length
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_length
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_bounds
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_bounds
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_interior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_interior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_free
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_free
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows.terminal_mem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows.terminal_mem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.neighbor_mem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.neighbor_mem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_finish
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_finish
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_closed
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_closed
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_step_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_step_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_back
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_back
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.common_occurrence
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.common_occurrence
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.site_visited
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.site_visited
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.unused_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.unused_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.unused_stem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.unused_stem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.unused_stroke
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.unused_stroke
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.unused_neighbor
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.unused_neighbor
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.unused_readback
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.unused_readback
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.no_survivors
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.no_survivors
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pass_incident
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pass_incident
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arcName_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arcName_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stroke_distinct
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stroke_distinct
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.sorted_arc_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.sorted_arc_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stroke_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stroke_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stroke_reverse
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stroke_reverse
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows.letter
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows.letter
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows.last_occ
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows.last_occ
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_first_vertex
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_first_vertex
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_joint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_joint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_last_vertex
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_last_vertex
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_first_site
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_first_site
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_last_site
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_last_site
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_letter_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_letter_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pass_first
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pass_first
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pass_letter
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pass_letter
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pass_last
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pass_last
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_pass_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_pass_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_incident
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_incident
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.at_vertex
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.at_vertex
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.incident_vertex
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.incident_vertex
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.vertex_coverage
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.vertex_coverage
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.piece_occurrence
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.piece_occurrence
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.image_mem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.image_mem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.image_vertex
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.image_vertex
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ordered_vertex_eq
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ordered_vertex_eq
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.consecutive_joint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.consecutive_joint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.shared_endpoints
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.shared_endpoints
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ordered_piece_ne
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ordered_piece_ne
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_piece_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_piece_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.within_route
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.within_route
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.first_last_meet
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.first_last_meet
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.different_pieces
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.different_pieces
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.shared_route_vertex
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.shared_route_vertex
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.between_routes
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.between_routes
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_step_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_step_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.route_sequence
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.route_sequence
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.surviving_chains
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.surviving_chains

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077RouteWords, `IU1077RoutePropagation, `IU1077RouteRemainder, `IU1077RoutePass, `IU1077RouteOrder, `IU1077RouteVertices, `IU1077RouteJoints, `IU1077RouteIntersections, `IU1077RouteReadback]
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
