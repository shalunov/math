import BinaryObstruction1634
import NativeScale1634
import NativeOrders1634
import NativeLocked1634
import SynchronizedGeneric1634
import FirstQuotients1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Syntax.LMSW.obstruction_excludes
#print axioms IU1634.Syntax.LMSW.obstruction_excludes
#check @IU1634.Syntax.LMSW.negative_iff
#print axioms IU1634.Syntax.LMSW.negative_iff
#check @IU1634.Native.scale_of_consistency
#print axioms IU1634.Native.scale_of_consistency
#check @IU1634.Native.lock_coded
#print axioms IU1634.Native.lock_coded
#check @IU1634.Native.synchronized_filters
#print axioms IU1634.Native.synchronized_filters
#check @IU1634.Native.Orders.ground_codes
#print axioms IU1634.Native.Orders.ground_codes
#check @IU1634.Native.first_quotients
#print axioms IU1634.Native.first_quotients
open Lean
run_cmd do
  let localModules := [`BinaryObstruction1634, `NativeScale1634, `NativeOrders1634, `NativeLocked1634, `SynchronizedGeneric1634, `FirstQuotients1634]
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

