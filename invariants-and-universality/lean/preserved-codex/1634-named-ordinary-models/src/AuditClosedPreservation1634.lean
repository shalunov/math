import ClosedPreservation1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.ClosedIn.meet
#print axioms IU1634.Internal.ClosedIn.meet
#check @IU1634.Internal.plain_closed
#print axioms IU1634.Internal.plain_closed
#check @IU1634.Internal.transpose_generic
#print axioms IU1634.Internal.transpose_generic
#check @IU1634.Internal.transpose_subsets
#print axioms IU1634.Internal.transpose_subsets
#check @IU1634.Internal.ClosedIn.read
#print axioms IU1634.Internal.ClosedIn.read
#check @IU1634.Internal.cohen_index
#print axioms IU1634.Internal.cohen_index
#check @IU1634.Internal.plain_index
#print axioms IU1634.Internal.plain_index
#check @IU1634.Internal.plain_continuum
#print axioms IU1634.Internal.plain_continuum
#check @IU1634.Internal.ClosedIn.preserve
#print axioms IU1634.Internal.ClosedIn.preserve
#check @IU1634.Internal.plain_first
#print axioms IU1634.Internal.plain_first
open Lean
run_cmd do
  let localModules := [`ClosedMeet1634, `SwapGeneric1634, `ClosedRead1634, `CohenIndex1634, `ClosedPreservation1634]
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
