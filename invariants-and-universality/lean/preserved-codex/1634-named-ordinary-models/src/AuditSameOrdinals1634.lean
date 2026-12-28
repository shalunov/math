import SameOrdinals1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.old_elements_bound
#print axioms IU1634.Internal.old_elements_bound
#check @IU1634.Internal.same_ordinals
#print axioms IU1634.Internal.same_ordinals
#check @IU1634.Internal.old_ordinal_sequences
#print axioms IU1634.Internal.old_ordinal_sequences
#check @IU1634.Internal.m2_ordinals
#print axioms IU1634.Internal.m2_ordinals
open Lean
run_cmd do
  let localModules := [`CheckBounds1634, `SameOrdinals1634]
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
