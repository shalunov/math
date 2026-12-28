import ImageEmbedding1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.GView.host_edge
#print axioms IU1634.Internal.GView.host_edge
#check @IU1634.Internal.image_trace
#print axioms IU1634.Internal.image_trace
#check @IU1634.Internal.image_selected
#print axioms IU1634.Internal.image_selected
#check @IU1634.Internal.Entries.signed
#print axioms IU1634.Internal.Entries.signed
#check @IU1634.Internal.image_embedding
#print axioms IU1634.Internal.image_embedding
#check @IU1634.Internal.graph_from_banks
#print axioms IU1634.Internal.graph_from_banks
open Lean
run_cmd do
  let localModules := [`StageImages1634, `ImageTrace1634, `SignedBank1634, `ImageEmbedding1634]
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
