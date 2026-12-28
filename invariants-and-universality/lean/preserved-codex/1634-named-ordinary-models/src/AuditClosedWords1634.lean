import ClosedWords1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.bounded_box
#print axioms IU1634.Internal.bounded_box
#check @IU1634.Internal.tag_table
#print axioms IU1634.Internal.tag_table
#check @IU1634.Internal.real_palette
#print axioms IU1634.Internal.real_palette
#check @IU1634.Internal.color_graph
#print axioms IU1634.Internal.color_graph
#check @IU1634.Internal.sides_exist
#print axioms IU1634.Internal.sides_exist
#check @IU1634.Internal.graph_bits
#print axioms IU1634.Internal.graph_bits
#check @IU1634.Internal.ClosedIn.sequences
#print axioms IU1634.Internal.ClosedIn.sequences
open Lean
run_cmd do
  let localModules := [`UpperColor1634, `ColorTags1634, `ColorPalette1634, `DisjointLabels1634, `GraphGuests1634, `ClosedWords1634]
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
