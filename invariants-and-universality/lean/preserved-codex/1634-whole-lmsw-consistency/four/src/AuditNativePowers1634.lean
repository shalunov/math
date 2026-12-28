import NativeBook1634
import NativeBooksRead1634
import NativePowerUpper1634
import NativeFresh1634
import NativeCohenLower1634
import NativePowers1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.book_below
#print axioms IU1634.Native.book_below
#check @IU1634.Native.book_read
#print axioms IU1634.Native.book_read
#check @IU1634.Native.bank_bound
#print axioms IU1634.Native.bank_bound
#check @IU1634.Native.first_upper
#print axioms IU1634.Native.first_upper
#check @IU1634.Native.row_diff
#print axioms IU1634.Native.row_diff
#check @IU1634.Native.grid_lower
#print axioms IU1634.Native.grid_lower
#check @IU1634.Native.right_lower
#print axioms IU1634.Native.right_lower
#check @IU1634.Native.left_lower
#print axioms IU1634.Native.left_lower
#check @IU1634.Native.count_power_lift
#print axioms IU1634.Native.count_power_lift
#check @IU1634.Native.first_powers
#print axioms IU1634.Native.first_powers
open Lean
run_cmd do
  let localModules := [`NativeBook1634, `NativeBooksRead1634, `NativePowerUpper1634, `NativeFresh1634, `NativeCohenLower1634, `NativePowers1634]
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

