import IU1077ExcursionReadback
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

#print IU1077.Cap.Development.Incidence.Sewing.Pattern.bankAction
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.B
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.J
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.returnWord
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.bankHops
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.returnIndex
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.isRaw
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.runJ
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.stage
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.FirstFree
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.FirstHit
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo
#print IU1077.Cap.Development.Incidence.Sewing.Pattern.CertifiedExcursion

#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bankAction_twice
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bankAction_twice
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.B_some
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.B_some
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.B_fixed
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.B_fixed
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.B_free
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.B_free
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.B_site
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.B_site
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.B_stem
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.B_stem
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.B_lookup
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.B_lookup
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.J_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.J_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.J_hop
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.J_hop
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.J_free
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.J_free
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.returnWord_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.returnWord_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.returnChain
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.returnChain
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.returnWord_unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.returnWord_unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.colour_counts
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.colour_counts
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.returnIndex_counts
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.returnIndex_counts
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.runJ_zero
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.runJ_zero
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.runJ_next
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.runJ_next
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.runJ_skip
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.runJ_skip
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.follows_runJ
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.follows_runJ
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_next
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_next
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.return_dest
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.return_dest
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.return_last
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.return_last
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_interior
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_interior
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_exit
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_exit
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_early
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_early
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_free_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.stage_free_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.firstFree_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.firstFree_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.firstHit_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.firstHit_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.firstHit_word_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.firstHit_word_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.firstHit_one
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.firstHit_one
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.immediate_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.immediate_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.return_index_unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.return_index_unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_wrap_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_wrap_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.turn_bank
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.turn_bank
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.turn_free
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.turn_free
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_even
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_even
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_odd
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_odd
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_start
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_start
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_end
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_end
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_internal
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_internal
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_terminal
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_terminal
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_turn
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_turn
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_certified
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.itinerary_certified
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.even
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.even
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.odd
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.odd
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.hit
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.hit
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.identifies
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.identifies
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.cut
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.cut
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.adjacent
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.ExcursionTo.adjacent
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.firstHit_excursion_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.firstHit_excursion_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.excursion_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.excursion_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.certified_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.certified_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.certified_word_iff
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.certified_word_iff
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.CertifiedExcursion.prefix
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.CertifiedExcursion.prefix
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.CertifiedExcursion.read
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.CertifiedExcursion.read
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.canonical_excursion
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.canonical_excursion
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.excursion_unique
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.excursion_unique
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_permutation
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.bank_permutation
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.positive_first_return
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.positive_first_return
#check @IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrence_excursion
#print axioms IU1077.Cap.Development.Incidence.Sewing.Pattern.occurrence_excursion

open Lean in
set_option maxHeartbeats 30000000 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`IU1077BankPermutation, `IU1077ReturnWord, `IU1077ReturnTrace, `IU1077ReturnInterior, `IU1077FirstFreeReturn, `IU1077ExcursionCuts, `IU1077ExcursionSteps, `IU1077CertifiedExcursion, `IU1077ExcursionUnique, `IU1077ExcursionReach, `IU1077ExcursionReadback]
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
