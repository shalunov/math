import IU1077PageReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.PageArc
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.PageVertex
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.PagePiece
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.posX
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.slabLeft
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.slabRight
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.anchor
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.centerX
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.InSlab
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.pagePoint
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.pageEnds
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.pageIncident
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.pageSign
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.arcHeight
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.OnArc
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.spokePoint
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.OnSpoke
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.OnPiece

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.page_finite
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.page_finite
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_index
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_index
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_index
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_index
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_index_stem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_index_stem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_stem_index
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_stem_index
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.page_no_cross
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.page_no_cross
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_order
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_order
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_intervals
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_intervals
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_endpoint_unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_endpoint_unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_incident
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_incident
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_avoids_site
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_avoids_site
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.posX_lt
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.posX_lt
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.posX_le
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.posX_le
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.posX_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.posX_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.anchor_label
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.anchor_label
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.anchor_orbit
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.anchor_orbit
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_coordinates
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_coordinates
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_rank
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_rank
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_ranks
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_ranks
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_serial
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.exterior_serial
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.site_slab
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.site_slab
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.center_slab
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.center_slab
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.slab_before
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.slab_before
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.slab_before_outside
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.slab_before_outside
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.slab_unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.slab_unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_padding
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_padding
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_after_rim
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_after_rim
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_before_rim
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_before_rim
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_before_outside
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_before_outside
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_slab_face
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_slab_face
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.posX_gap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.posX_gap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_slab_gap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_slab_gap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pagePoint_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pagePoint_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pageEnds_ne
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pageEnds_ne
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.page_has_incidence
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.page_has_incidence
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.page_endpoints
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.page_endpoints
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.incident_on_piece
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.incident_on_piece
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_nonneg
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_nonneg
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_above
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_above
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_below
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_below
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_baseline
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_baseline
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_baseline_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.arc_baseline_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.nested_height
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.nested_height
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.same_page_disjoint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.same_page_disjoint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_under_slab
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_under_slab
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.opposite_baseline
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.opposite_baseline
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_height
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_height
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_slab
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_slab
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_baseline
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_baseline
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_center
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_center
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_intersection
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.spoke_intersection
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_spoke_intersection
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_spoke_intersection
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_spoke_disjoint
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_spoke_disjoint
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.center_off_arc
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.center_off_arc
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.page_vertex_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.page_vertex_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.named_baseline
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.named_baseline
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.meeting_named
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.meeting_named
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.piece_intersection
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.piece_intersection
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.piece_disjoint_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.piece_disjoint_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.fan_site_incidence
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.fan_site_incidence
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_serial
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_serial
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.fan_empty_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.fan_empty_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.fan_singleton_exterior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.fan_singleton_exterior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.upper_graph
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.upper_graph
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.lower_graph
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.lower_graph
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.fan_graph
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.fan_graph
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.page_piece_readback
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.page_piece_readback

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077PageArcs, `IU1077FanSlabs, `IU1077BankSlabs, `IU1077PagePieces, `IU1077ArcSeparation, `IU1077SpokeSeparation, `IU1077PieceIntersection, `IU1077PageReadback]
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
