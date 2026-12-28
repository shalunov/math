import ResolvedLimit1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.request_count
#print axioms IU1634.Internal.request_count
#check @IU1634.Internal.decide_crossings
#print axioms IU1634.Internal.decide_crossings
#check @IU1634.Internal.exact_signs
#print axioms IU1634.Internal.exact_signs
#check @IU1634.Internal.step_code_in
#print axioms IU1634.Internal.step_code_in
#check @IU1634.Internal.Descent.full_range
#print axioms IU1634.Internal.Descent.full_range
#check @IU1634.Internal.resolved_limit
#print axioms IU1634.Internal.resolved_limit
open Lean
run_cmd do
  let localModules := [`MixedRequests1634, `MixedDecision1634, `ExactSigns1634, `AnswerStep1634, `ResolvedLimit1634]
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
