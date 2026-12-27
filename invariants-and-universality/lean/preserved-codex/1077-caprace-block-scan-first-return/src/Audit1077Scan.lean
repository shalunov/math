import IU1077ScanReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.scanAt
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.scanTime
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.wrapSlot
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.FirstBlockReturn
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.BlockHistory
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.scanHistory
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.scanSurvivor
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.wireLength
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.orientedAt
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.orientedWire
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.scanFlag
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.BoundaryIndex
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.boundaryRun
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.boundarySlice

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scanTime_pos
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scanTime_pos
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_step
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_power
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_power
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_rim_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_rim_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_in_face
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_in_face
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_in_bounds
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_in_bounds
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_nonfree_mate
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_nonfree_mate
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_local_free
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_local_free
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrapSlot_first
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrapSlot_first
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrapSlot_last
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrapSlot_last
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrapSlot_next
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrapSlot_next
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_scan
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_scan
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_offset
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_offset
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_free_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_free_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_finish
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_finish
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_rim_zero
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_rim_zero
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_rim_one
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_rim_one
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_rear
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_rear
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_front
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_front
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_order
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_order
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_stem_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_stem_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_interior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_interior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_zero_width
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wrap_zero_width
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_finish
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_finish
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_early
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_early
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_minimal
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_minimal
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_first_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_first_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_first_unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_first_unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_hit_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_hit_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_terminal_tag
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_terminal_tag
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_triangle
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_triangle
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_rim_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_rim_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_border_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_border_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_border_wrap
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_border_wrap
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_border_singleton
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_border_singleton
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_border_empty
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_border_empty
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_history
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_history
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.BlockHistory.read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.BlockHistory.read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.BlockHistory.first
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.BlockHistory.first
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.BlockHistory.identifies
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.BlockHistory.identifies
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.BlockHistory.unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.BlockHistory.unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_history_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_history_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_orientation
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_orientation
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_wire_odd
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_wire_odd
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.oriented_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.oriented_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.oriented_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.oriented_end
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.oriented_stroke
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.oriented_stroke
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_wire_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_wire_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_wire_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_wire_end
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_wire_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_wire_step
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scanFlag_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scanFlag_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scanFlag_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scanFlag_end
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scanFlag_step
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scanFlag_step
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_join
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_join
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_wire
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_wire
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_scan
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_scan
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_join
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_join
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_end
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_crossing
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_crossing
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_advance
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_advance
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundarySlice_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundarySlice_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_history
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_history
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_slice_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_slice_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_stems
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_stems
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_local_zero
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.scan_local_zero
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_tags
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.boundary_tags
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.block_first_return
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.block_first_return
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.block_wrap_itinerary
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.block_wrap_itinerary
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_block_scan
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_block_scan

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077ScanPositions, `IU1077ScanWrap, `IU1077ScanStems, `IU1077ScanReturn, `IU1077ScanCases, `IU1077ScanHistory, `IU1077ScanWire, `IU1077ScanBoundary, `IU1077ScanSlices, `IU1077ScanReadback]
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
