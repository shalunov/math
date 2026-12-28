import ActualTrace1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.avoid_misses
#print axioms IU1634.Internal.avoid_misses
#check @IU1634.Internal.plays_hit
#print axioms IU1634.Internal.plays_hit
#check @IU1634.Internal.add_literal
#print axioms IU1634.Internal.add_literal
#check @IU1634.Internal.fit_finite
#print axioms IU1634.Internal.fit_finite
#check @IU1634.Internal.add_open
#print axioms IU1634.Internal.add_open
#check @IU1634.Internal.add_exclusion
#print axioms IU1634.Internal.add_exclusion
#check @IU1634.Internal.trace_truth
#print axioms IU1634.Internal.trace_truth
#check @IU1634.Internal.trace_record
#print axioms IU1634.Internal.trace_record
#check @IU1634.Internal.record_bounded
#print axioms IU1634.Internal.record_bounded
#check @IU1634.Internal.roster_exists
#print axioms IU1634.Internal.roster_exists
#check @IU1634.Internal.continuation_trace
#print axioms IU1634.Internal.continuation_trace
#check @IU1634.Internal.winning_roster
#print axioms IU1634.Internal.winning_roster
open Lean
run_cmd do
  let localModules := [`TraceLiterals1634, `TraceRefinement1634, `TraceDense1634, `TraceSignals1634, `TraceTruth1634, `TraceRecords1634, `TraceRoster1634, `ActualTrace1634]
  let env ← getEnv
  for source in localModules do
    let some idx := env.header.moduleNames.idxOf? source
      | throwError "Missing module {source}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty module {source}"
    for decl in names.qsort Name.lt do
      let used ← collectAxioms decl
      for ax in used do
        unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
          throwError "Unexpected dependency {ax} in {decl}"
      IO.println s!"verified\t{source}\t{decl}\t{used}"
