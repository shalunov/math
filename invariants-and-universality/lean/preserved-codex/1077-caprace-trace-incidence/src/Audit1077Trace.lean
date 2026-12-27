import IU1077IncidenceFilling
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Cut
#print IU1077.Cap.Development.Incidence.BoundaryStep
#print IU1077.Cap.Development.Incidence.BoundaryTrace
#print IU1077.Cap.Development.Incidence.Backtrack
#print IU1077.Cap.Development.Incidence.RootedFace
#print IU1077.Cap.Development.Incidence.PreDiagram
#print IU1077.Cap.Development.Incidence.Sewing.Closes
#print IU1077.Cap.Development.Incidence.Sewing.Stitched
#print IU1077.Cap.Development.Incidence.Sewing.MarkedFace
#print IU1077.Cap.Development.Incidence.Sewing.Pattern
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Weld
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Tie
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Address
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.LocalMove
#check @IU1077.Cap.Development.Incidence.Cut.opposite
#print axioms IU1077.Cap.Development.Incidence.Cut.opposite
#check @IU1077.Cap.Development.Incidence.BoundaryStep.opposite
#print axioms IU1077.Cap.Development.Incidence.BoundaryStep.opposite
#check @IU1077.Cap.Development.Incidence.BoundaryStep.move
#print axioms IU1077.Cap.Development.Incidence.BoundaryStep.move
#check @IU1077.Cap.Development.Incidence.BoundaryStep.before
#print axioms IU1077.Cap.Development.Incidence.BoundaryStep.before
#check @IU1077.Cap.Development.Incidence.BoundaryStep.after
#print axioms IU1077.Cap.Development.Incidence.BoundaryStep.after
#check @IU1077.Cap.Development.Incidence.BoundaryTrace.concat
#print axioms IU1077.Cap.Development.Incidence.BoundaryTrace.concat
#check @IU1077.Cap.Development.Incidence.BoundaryTrace.opposite
#print axioms IU1077.Cap.Development.Incidence.BoundaryTrace.opposite
#check @IU1077.Cap.Development.Incidence.BoundaryTrace.length_opposite
#print axioms IU1077.Cap.Development.Incidence.BoundaryTrace.length_opposite
#check @IU1077.Cap.Development.Incidence.BoundaryTrace.chain
#print axioms IU1077.Cap.Development.Incidence.BoundaryTrace.chain
#check @IU1077.Cap.Development.Incidence.BoundaryTrace.move
#print axioms IU1077.Cap.Development.Incidence.BoundaryTrace.move
#check @IU1077.Cap.Development.Incidence.Move.decompose
#print axioms IU1077.Cap.Development.Incidence.Move.decompose
#check @IU1077.Cap.Development.Incidence.trace_iff
#print axioms IU1077.Cap.Development.Incidence.trace_iff
#check @IU1077.Cap.Development.Incidence.upstairs_trace
#print axioms IU1077.Cap.Development.Incidence.upstairs_trace
#check @IU1077.Cap.Development.Incidence.Backtrack.valid
#print axioms IU1077.Cap.Development.Incidence.Backtrack.valid
#check @IU1077.Cap.Development.Incidence.Backtrack.undo
#print axioms IU1077.Cap.Development.Incidence.Backtrack.undo
#check @IU1077.Cap.Development.Incidence.Backtrack.suffix
#print axioms IU1077.Cap.Development.Incidence.Backtrack.suffix
#check @IU1077.Cap.Development.Incidence.Backtrack.telescope
#print axioms IU1077.Cap.Development.Incidence.Backtrack.telescope
#check @IU1077.Cap.Development.Incidence.signed_incidence
#print axioms IU1077.Cap.Development.Incidence.signed_incidence
#check @IU1077.Cap.Development.Incidence.circuit_forward
#print axioms IU1077.Cap.Development.Incidence.circuit_forward
#check @IU1077.Cap.Development.Incidence.circuit_reverse
#print axioms IU1077.Cap.Development.Incidence.circuit_reverse
#check @IU1077.Cap.Development.Incidence.circuit_closed
#print axioms IU1077.Cap.Development.Incidence.circuit_closed
#check @IU1077.Cap.Development.Incidence.RootedFace.incidence
#print axioms IU1077.Cap.Development.Incidence.RootedFace.incidence
#check @IU1077.Cap.Development.Incidence.RootedFace.attached
#print axioms IU1077.Cap.Development.Incidence.RootedFace.attached
#check @IU1077.Cap.Development.Incidence.RootedFace.closed
#print axioms IU1077.Cap.Development.Incidence.RootedFace.closed
#check @IU1077.Cap.Development.Incidence.bouquet_closed
#print axioms IU1077.Cap.Development.Incidence.bouquet_closed
#check @IU1077.Cap.Development.Incidence.Cut.readback
#print axioms IU1077.Cap.Development.Incidence.Cut.readback
#check @IU1077.Cap.Development.Incidence.BoundaryStep.readback
#print axioms IU1077.Cap.Development.Incidence.BoundaryStep.readback
#check @IU1077.Cap.Development.Incidence.BoundaryTrace.readback
#print axioms IU1077.Cap.Development.Incidence.BoundaryTrace.readback
#check @IU1077.Cap.Development.Incidence.BoundaryTrace.bound
#print axioms IU1077.Cap.Development.Incidence.BoundaryTrace.bound
#check @IU1077.Cap.Development.Incidence.BoundaryTrace.preDiagram
#print axioms IU1077.Cap.Development.Incidence.BoundaryTrace.preDiagram
#check @IU1077.Cap.Development.Incidence.upstairs_preDiagram
#print axioms IU1077.Cap.Development.Incidence.upstairs_preDiagram
#check @IU1077.Cap.Development.Incidence.Sewing.scan_free
#print axioms IU1077.Cap.Development.Incidence.Sewing.scan_free
#check @IU1077.Cap.Development.Incidence.Sewing.nested
#print axioms IU1077.Cap.Development.Incidence.Sewing.nested
#check @IU1077.Cap.Development.Incidence.Sewing.sew
#print axioms IU1077.Cap.Development.Incidence.Sewing.sew
#check @IU1077.Cap.Development.Incidence.Sewing.mark
#print axioms IU1077.Cap.Development.Incidence.Sewing.mark
#check @IU1077.Cap.Development.Incidence.Sewing.Stitched.distinct
#print axioms IU1077.Cap.Development.Incidence.Sewing.Stitched.distinct
#check @IU1077.Cap.Development.Incidence.Sewing.Stitched.closed
#print axioms IU1077.Cap.Development.Incidence.Sewing.Stitched.closed
#check @IU1077.Cap.Development.Incidence.Sewing.Stitched.by_key
#print axioms IU1077.Cap.Development.Incidence.Sewing.Stitched.by_key
#check @IU1077.Cap.Development.Incidence.Sewing.MarkedFace.labels_contour
#print axioms IU1077.Cap.Development.Incidence.Sewing.MarkedFace.labels_contour
#check @IU1077.Cap.Development.Incidence.Sewing.pattern
#print axioms IU1077.Cap.Development.Incidence.Sewing.pattern
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.banks
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.banks
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.banks_turn
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.banks_turn
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.tail_label
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.tail_label
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.tip_label
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.tip_label
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.finite_edges
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.finite_edges
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.finite_vertices
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.finite_vertices
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.endpoints
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.endpoints
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Walk.read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.literal_boundary
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.literal_boundary
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.literal_length
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.literal_length
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.face_walk
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.face_walk
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.oriented_tile
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.oriented_tile
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.connected_vertices
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.connected_vertices
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.end_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.end_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.sides_nodup
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.sides_nodup
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.balanced
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.balanced
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.partner_incidence
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.partner_incidence
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.layout
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.layout
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.atSide_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.atSide_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.matching
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.matching
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pair_endpoints
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pair_endpoints
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.LocalMove.valid
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.LocalMove.valid
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.sewn_move
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.sewn_move
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.contract_contour
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.contract_contour
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.contour_compare
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.contour_compare
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.contract_perimeter
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.contract_perimeter
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.LocalMove.project
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.LocalMove.project
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.projects_original
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.projects_original
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.size_formula
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.size_formula
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.vertex_readback
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.vertex_readback
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_readback
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_readback
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.incidence_data
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.incidence_data
#check @IU1077.Cap.Development.Incidence.BoundaryTrace.glue
#print axioms IU1077.Cap.Development.Incidence.BoundaryTrace.glue
#check @IU1077.Cap.Development.Incidence.contraction_iff_gluing
#print axioms IU1077.Cap.Development.Incidence.contraction_iff_gluing
#check @IU1077.Cap.Development.Incidence.spur_filling
#print axioms IU1077.Cap.Development.Incidence.spur_filling
#check @IU1077.Cap.Development.Incidence.upstairs_glued
#print axioms IU1077.Cap.Development.Incidence.upstairs_glued

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077BoundaryStep, `IU1077BoundaryTrace, `IU1077FreeBacktrack, `IU1077SignedChambers, `IU1077FacialReadback, `IU1077SpurReduction, `IU1077SewnPorts, `IU1077MarkedFaces, `IU1077StemSeams, `IU1077SeamVertices, `IU1077SeamWalk, `IU1077AttachedFaces, `IU1077SeamRoutes, `IU1077PairedSides, `IU1077SideAddresses, `IU1077GluedMoves, `IU1077GluedContraction, `IU1077IncidenceFilling]
  let selected : NameSet := modules.foldl (fun s n => s.insert n) {}
  let mut visited : NameSet := {}
  let mut count : Nat := 0
  for (n,_) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !selected.contains owner then continue
    visited := visited.insert owner
    let ax ← collectAxioms n
    for a in ax do
      unless allowed.contains a do throwError "unexpected axiom {a} on {n}"
    IO.println s!"AXIOMS {owner} {n} {ax}"
    count := count + 1
  for owner in modules do
    unless visited.contains owner do throwError "missing module {owner}"
  logInfo m!"Standard axiom audit passed on {count} declarations across {modules.size} modules."
