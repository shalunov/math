import WordSupport1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.maximal_chain
#print axioms IU1634.Internal.maximal_chain
#check @IU1634.Internal.probes_small
#print axioms IU1634.Internal.probes_small
#check @IU1634.Internal.probe_capture
#print axioms IU1634.Internal.probe_capture
#check @IU1634.Internal.thin_support
#print axioms IU1634.Internal.thin_support
#check @IU1634.Internal.disjoint_family
#print axioms IU1634.Internal.disjoint_family
open Lean
run_cmd do
  let localModules := [`MaximalChain1634, `GroundFibres1634, `ProbeFamilies1634, `ProbeCapture1634, `WordSupport1634]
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
