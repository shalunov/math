import NativeTiers1634
import NativeRowFusion1634
import NativeLockFusion1634
import NativeMasks1634
import NativeMaskBits1634
import NativePayload1634
import NativeLockChain1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Lock.data_iff
#print axioms IU1634.Native.Lock.data_iff
#check @IU1634.Native.Lock.row_fusion
#print axioms IU1634.Native.Lock.row_fusion
#check @IU1634.Native.Lock.block_closed
#print axioms IU1634.Native.Lock.block_closed
#check @IU1634.Native.Lock.plain_one
#print axioms IU1634.Native.Lock.plain_one
#check @IU1634.Native.Lock.bit_mask
#print axioms IU1634.Native.Lock.bit_mask
#check @IU1634.Native.Lock.lock_signed
#print axioms IU1634.Native.Lock.lock_signed
#check @IU1634.Native.Lock.plain_chain
#print axioms IU1634.Native.Lock.plain_chain
#check @IU1634.Native.Lock.plain_three
#print axioms IU1634.Native.Lock.plain_three
open Lean
run_cmd do
  let localModules := [`NativeTiers1634, `NativeRowFusion1634, `NativeLockFusion1634, `NativeMasks1634, `NativeMaskBits1634, `NativePayload1634, `NativeLockChain1634]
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

