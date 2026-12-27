import IU1077WireReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.wirePos
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.wireAt
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.wireHue
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Crossed
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.wireParity
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.wireBit
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.survivorWire

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireAt_mem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireAt_mem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wirePos_bound
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wirePos_bound
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wirePos_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wirePos_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wirePos_unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wirePos_unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wirePos_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wirePos_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireAt_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireAt_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireAt_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireAt_end
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_odd
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_odd
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_ends
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_ends
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireHue_even
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireHue_even
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireHue_odd
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireHue_odd
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireHue_alternates
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireHue_alternates
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireHue_other
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireHue_other
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_letter_hue
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_letter_hue
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_stroke
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_stroke
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_adjacent
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_adjacent
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_start_free
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_start_free
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_end_free
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_end_free
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_neighbors
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_neighbors
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_interior_steps
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_interior_steps
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_stroke_indices
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_stroke_indices
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_saturated
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_saturated
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_rawBank_positions
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_rawBank_positions
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_step_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_step_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_rawBank_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_rawBank_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_connected
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_connected
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_closed
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_closed
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_component
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_component
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_free_sites
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_free_sites
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_stroke
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_stroke
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_project
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_project
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireParity_even
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireParity_even
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireParity_odd
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireParity_odd
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireParity_next
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireParity_next
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wireParity_adjacent
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wireParity_adjacent
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_invariant
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_invariant
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_invariant
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_invariant
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_prefix
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_prefix
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_anchor
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_anchor
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_complete
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_complete
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_reach_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_reach_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_same_site
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_same_site
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_ends_bit
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_ends_bit
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.survivorWire_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.survivorWire_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_partition
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_partition
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_slice
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_slice
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_endpoint_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_endpoint_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_same_address
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_same_address
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_pair_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_pair_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_address_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_address_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_before_after
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_before_after
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_direct_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_direct_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_direct
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_direct
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_saturation
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.wire_saturation
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.survivor_wires
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.survivor_wires
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_sites
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.crossed_sites

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077WirePositions, `IU1077WireLetters, `IU1077WireNeighbors, `IU1077WireComponent, `IU1077WireInvariant, `IU1077WireReach, `IU1077WirePartition, `IU1077WireSites, `IU1077WireReadback]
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
