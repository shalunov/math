import NamedSigmaSyntax1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
#check @IU1634.Internal.square_formula_iff
#print axioms IU1634.Internal.square_formula_iff
#check @IU1634.Internal.patch_closed_iff
#print axioms IU1634.Internal.patch_closed_iff
#check @IU1634.Internal.InternalFSigma.external
#print axioms IU1634.Internal.InternalFSigma.external
#check @IU1634.Internal.fsigma_formula_iff
#print axioms IU1634.Internal.fsigma_formula_iff
#check @IU1634.Internal.fsigma_test_code
#print axioms IU1634.Internal.fsigma_test_code
open Lean
run_cmd do
  let localModules := [`NamedSquareSyntax1634, `CylinderTruth1634, `NamedSigmaSyntax1634]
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
