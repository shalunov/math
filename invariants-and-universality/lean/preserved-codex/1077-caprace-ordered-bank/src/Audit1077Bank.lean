import IU1077BankPairing
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Occ
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.offset
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.frontPos
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.rearPos
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.rimPos
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.borderPos
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.site
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.StemOcc
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.FreeOcc
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.bankMate
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.RawStep
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Hue
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Stroke
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Reached
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Advance
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.colours
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.port_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.port_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.offset_mono
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.offset_mono
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.offset_next
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.offset_next
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.block_before
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.block_before
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rear_width
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rear_width
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.block_size
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.block_size
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.index_left
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.index_left
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.index_right
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.index_right
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.index_turn
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.index_turn
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.in_block
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.in_block
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stem_zip
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stem_zip
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stem_bank
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stem_bank
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.read_occurrence
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.read_occurrence
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.front_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.front_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rear_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rear_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.border_size
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.border_size
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.border_at
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.border_at
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.front_val
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.front_val
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rear_val
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rear_val
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_val
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_val
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.border_val
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.border_val
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.front_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.front_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rear_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rear_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.rim_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.border_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.border_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.site_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.site_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.site_injective
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.site_injective
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_domain
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_domain
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.front_before_rear
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.front_before_rear
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.separated
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.separated
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.nested
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.nested
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.symm
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.symm
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.ne
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.ne
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.ordered
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.ordered
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.entry
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.entry
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.reverses
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.BankStep.reverses
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_noncrossing
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_noncrossing
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.site_terminal
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.site_terminal
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.site_free
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.site_free
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.from_front
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.from_front
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.from_rear
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.from_rear
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.from_rim
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.from_rim
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.from_border
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.from_border
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stem_or_site
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stem_or_site
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.free_iff_site
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.free_iff_site
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_some
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_some
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_partial
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_partial
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_defined
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_defined
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_none
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_none
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_total
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_total
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_noncrossing
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.raw_noncrossing
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.RawStep.symm
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.RawStep.symm
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.RawStep.unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.RawStep.unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.RawStep.ne
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.RawStep.ne
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.RawStep.reverses
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.RawStep.reverses
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Stroke.symm
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Stroke.symm
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Stroke.unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Stroke.unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Stroke.reverses
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Stroke.reverses
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_degree
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_degree
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.survivor_degree
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.survivor_degree
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.odd
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.odd
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.reverses
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.reverses
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.ne
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.ne
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.identifies
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.identifies
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Advance.predecessor
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Advance.predecessor
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Advance.successor
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Advance.successor
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.FreeOcc.no_incoming
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.FreeOcc.no_incoming
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.continue_if_stem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.continue_if_stem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.FreeOcc.terminates
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.FreeOcc.terminates
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pairing_path
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pairing_path
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pairing_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pairing_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.history
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.history
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.visits
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.visits
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.same_side
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.same_side
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.start_fresh
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.start_fresh
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.bank_fresh
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.bank_fresh
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.raw_fresh
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.raw_fresh
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.distinct
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.distinct
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.bound
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.bound
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows.concat
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows.concat
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.follows
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.follows
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.colours_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.colours_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.prepend
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.prepend
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows.toChain
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Follows.toChain
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.interior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.Chain.interior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.coloured_pairing
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.coloured_pairing
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.pair_certificate
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.pair_certificate
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.from_survivor
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.from_survivor
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ordered_pairing
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ordered_pairing

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077BankOffsets, `IU1077BankPositions, `IU1077BankChords, `IU1077BankSurvivors, `IU1077BankColours, `IU1077BankTermination, `IU1077BankSimple, `IU1077BankWalk, `IU1077BankPairing]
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
