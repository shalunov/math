import CertifiedEnding1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.CodedSigmaOutcome.ordinary
#print axioms IU1634.Internal.CodedSigmaOutcome.ordinary
#check @IU1634.Internal.certify_bundle
#print axioms IU1634.Internal.certify_bundle
#check @IU1634.Internal.coded_ending
#print axioms IU1634.Internal.coded_ending
#check @IU1634.Internal.actual_graph
#print axioms IU1634.Internal.actual_graph
open Lean
run_cmd do
  let localModules := [`SigmaCertificate1634, `CertifiedEnding1634]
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
