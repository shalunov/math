import RightRead1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.net_dense
#print axioms IU1634.Internal.net_dense
#check @IU1634.Internal.net_schedule
#print axioms IU1634.Internal.net_schedule
#check @IU1634.Internal.countable_net
#print axioms IU1634.Internal.countable_net
#check @IU1634.Internal.thin_read
#print axioms IU1634.Internal.thin_read
#check @IU1634.Internal.small_reading
#print axioms IU1634.Internal.small_reading
open Lean
run_cmd do
  let localModules := [`WidthNet1634, `NetCode1634, `NetSchedule1634, `CountableNet1634, `RightRead1634]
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
