import PlainNameDiagonal1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
#check @IU1634.Internal.choose_test
#print axioms IU1634.Internal.choose_test
#check @IU1634.Internal.plain_name_diagonal
#print axioms IU1634.Internal.plain_name_diagonal
open Lean
run_cmd do
  let localModules := [`UniformFormula1634, `PlainNameDiagonal1634]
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
