import CommonEndings1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.countable_generic
#print axioms IU1634.Internal.countable_generic
#check @IU1634.Internal.restrict_product
#print axioms IU1634.Internal.restrict_product
#check @IU1634.Internal.simultaneous
#print axioms IU1634.Internal.simultaneous
#check @IU1634.Internal.m3_sample
#print axioms IU1634.Internal.m3_sample
open Lean
run_cmd do
  let localModules := [`CommonGeneric1634, `ProductRestriction1634, `CommonEndings1634]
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
