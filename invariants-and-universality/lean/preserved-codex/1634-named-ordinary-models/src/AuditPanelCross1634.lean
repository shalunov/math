import PanelCross1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.blanks_small
#print axioms IU1634.Internal.blanks_small
#check @IU1634.Internal.GView.finish
#print axioms IU1634.Internal.GView.finish
#check @IU1634.Internal.panel_dense
#print axioms IU1634.Internal.panel_dense
#check @IU1634.Internal.tight_rows
#print axioms IU1634.Internal.tight_rows
#check @IU1634.Internal.pool_column
#print axioms IU1634.Internal.pool_column
#check @IU1634.Internal.Coherent.together
#print axioms IU1634.Internal.Coherent.together
#check @IU1634.Internal.free_column
#print axioms IU1634.Internal.free_column
open Lean
run_cmd do
  let localModules := [`MarkCells1634, `EnlargeView1634, `GPanel1634, `TightRows1634, `PanelUnion1634, `PanelCross1634]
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
