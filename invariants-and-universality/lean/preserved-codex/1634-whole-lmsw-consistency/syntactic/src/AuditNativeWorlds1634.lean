import NativeCheck1634
import NativeEmbedding1634
import NativeInfinity1634
import NativeChoice1634
import NativeLabels1634
import NativeValuation1634
import NativeWorlds1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.check_exists
#print axioms IU1634.Native.check_exists
#check @IU1634.Native.inc_mem
#print axioms IU1634.Native.inc_mem
#check @IU1634.Native.inc_ordinal
#print axioms IU1634.Native.inc_ordinal
#check @IU1634.Native.infinity
#print axioms IU1634.Native.infinity
#check @IU1634.Native.choice
#print axioms IU1634.Native.choice
#check @IU1634.Native.generic_name
#print axioms IU1634.Native.generic_name
#check @IU1634.Native.literal_val
#print axioms IU1634.Native.literal_val
#check @IU1634.Syntax.ordinary_iff
#print axioms IU1634.Syntax.ordinary_iff
#check @IU1634.Syntax.constants_iff
#print axioms IU1634.Syntax.constants_iff
#check @IU1634.Native.ordinary_laws
#print axioms IU1634.Native.ordinary_laws
#check @IU1634.Native.product_worlds
#print axioms IU1634.Native.product_worlds
open Lean
run_cmd do
  let localModules := [`NativeCheck1634, `NativeEmbedding1634, `NativeInfinity1634, `NativeChoice1634, `NativeLabels1634, `NativeValuation1634, `NativeWorlds1634]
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

