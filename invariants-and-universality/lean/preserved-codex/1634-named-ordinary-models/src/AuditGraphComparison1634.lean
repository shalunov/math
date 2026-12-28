import GraphComparison1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.graph_table_name
#print axioms IU1634.Internal.graph_table_name
#check @IU1634.Internal.CodingFrame.table_function
#print axioms IU1634.Internal.CodingFrame.table_function
#check @IU1634.Internal.frame_universal
#print axioms IU1634.Internal.frame_universal
#check @IU1634.Internal.graph_uniform
#print axioms IU1634.Internal.graph_uniform
#check @IU1634.Internal.shared_comparison
#print axioms IU1634.Internal.shared_comparison
open Lean
run_cmd do
  let localModules := [`GraphFormula1634, `GraphTableName1634, `GraphTableFunction1634, `FrameLabels1634, `FrameUniversal1634, `GraphUniform1634, `GraphComparison1634]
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
