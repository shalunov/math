import NativeProbe1634
import NativeGuest1634
import NativeDispute1634
import NativeObstruction1634
import NativeNegative1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Lock.realized
#print axioms IU1634.Native.Lock.realized
#check @IU1634.Native.Lock.no_escape
#print axioms IU1634.Native.Lock.no_escape
#check @IU1634.Native.Lock.obstruction
#print axioms IU1634.Native.Lock.obstruction
#check @IU1634.Native.Lock.named_negative
#print axioms IU1634.Native.Lock.named_negative
#check @IU1634.Native.Lock.ordinary_negative
#print axioms IU1634.Native.Lock.ordinary_negative
#check @IU1634.Native.Lock.con_negative
#print axioms IU1634.Native.Lock.con_negative
open Lean
run_cmd do
  let localModules := [`NativeProbe1634, `NativeGuest1634, `NativeDispute1634, `NativeObstruction1634, `NativeNegative1634]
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

