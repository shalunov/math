import NativeSmallSets1634
import NativeTrace1634
import NativeConflict1634
import NativeWordBound1634
import NativeSigned1634
import NativeSignedPair1634
import NativeSignedAdd1634
import NativeFirstScale1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.small_sets
#print axioms IU1634.Native.small_sets
#check @IU1634.Native.separating_set
#print axioms IU1634.Native.separating_set
#check @IU1634.Native.word_bound
#print axioms IU1634.Native.word_bound
#check @IU1634.Native.signed_chain
#print axioms IU1634.Native.signed_chain
#check @IU1634.Native.signed_pair
#print axioms IU1634.Native.signed_pair
#check @IU1634.Native.signed_add
#print axioms IU1634.Native.signed_add
#check @IU1634.Native.first_chain
#print axioms IU1634.Native.first_chain
#check @IU1634.Native.first_scales
#print axioms IU1634.Native.first_scales
#check @IU1634.Native.prep_maps
#print axioms IU1634.Native.prep_maps
open Lean
run_cmd do
  let localModules := [`NativeSmallSets1634, `NativeTrace1634, `NativeConflict1634, `NativeWordBound1634, `NativeSigned1634, `NativeSignedPair1634, `NativeSignedAdd1634, `NativeFirstScale1634]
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

