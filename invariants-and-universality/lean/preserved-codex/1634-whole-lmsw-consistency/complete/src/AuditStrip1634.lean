import StripGrid1634
import StripAbstract1634
import StripConditions1634
import StripSupport1634
import StripComplement1634
import StripDiagonal1634
import StripMixture1634
import StripRange1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Strip.Grid.abstract_square
#print axioms IU1634.Native.Strip.Grid.abstract_square
#check @IU1634.Native.Strip.Grid.complement
#print axioms IU1634.Native.Strip.Grid.complement
#check @IU1634.Native.Strip.Grid.diagonal
#print axioms IU1634.Native.Strip.Grid.diagonal
#check @IU1634.Native.Strip.Grid.mixture
#print axioms IU1634.Native.Strip.Grid.mixture
#check @IU1634.Native.Strip.Grid.sequence
#print axioms IU1634.Native.Strip.Grid.sequence
open Lean
run_cmd do
  let localModules := [`StripGrid1634, `StripAbstract1634, `StripConditions1634, `StripSupport1634, `StripComplement1634, `StripDiagonal1634, `StripMixture1634, `StripRange1634]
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

