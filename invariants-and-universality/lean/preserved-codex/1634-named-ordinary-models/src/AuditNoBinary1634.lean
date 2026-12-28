import NoBinary1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.reversible_point
#print axioms IU1634.Internal.reversible_point
#check @IU1634.Internal.host_plan
#print axioms IU1634.Internal.host_plan
#check @IU1634.Internal.response_law
#print axioms IU1634.Internal.response_law
#check @IU1634.Internal.omit_word
#print axioms IU1634.Internal.omit_word
#check @IU1634.Internal.word_omitted
#print axioms IU1634.Internal.word_omitted
#check @IU1634.Internal.plain_negative
#print axioms IU1634.Internal.plain_negative
open Lean
run_cmd do
  let localModules := [`ErasePoint1634, `TwoReadings1634, `HostSupport1634, `WordSignals1634, `RepresentationLaw1634, `UnseenWord1634, `NoBinary1634]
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
