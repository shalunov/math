import EndingUniversals1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.left_bundle
#print axioms IU1634.Internal.left_bundle
#check @IU1634.Internal.guest_words
#print axioms IU1634.Internal.guest_words
#check @IU1634.Internal.universal_bundle
#print axioms IU1634.Internal.universal_bundle
#check @IU1634.Internal.continuation_universal
#print axioms IU1634.Internal.continuation_universal
#check @IU1634.Internal.comparison_universal
#print axioms IU1634.Internal.comparison_universal
#check @IU1634.Internal.graph_endings
#print axioms IU1634.Internal.graph_endings
open Lean
run_cmd do
  let localModules := [`BundleLabels1634, `GuestWords1634, `UniversalBundle1634, `EndingUniversals1634]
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
