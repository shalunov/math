import GlassRaw1634
import GlassOrder1634
import GlassChain1634
import GlassColumn1634
import GlassCover1634
import GlassTrace1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.Glass.setup
#print axioms IU1634.Native.Glass.setup
#check @IU1634.Native.Glass.System.coded_size
#print axioms IU1634.Native.Glass.System.coded_size
#check @IU1634.Native.Glass.System.chain
#print axioms IU1634.Native.Glass.System.chain
#check @IU1634.Native.Glass.System.cover
#print axioms IU1634.Native.Glass.System.cover
#check @IU1634.Native.Glass.System.forbid
#print axioms IU1634.Native.Glass.System.forbid
#check @IU1634.Native.Glass.System.trace
#print axioms IU1634.Native.Glass.System.trace
open Lean
run_cmd do
  let localModules := [`GlassRaw1634, `GlassOrder1634, `GlassChain1634, `GlassColumn1634, `GlassCover1634, `GlassTrace1634]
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

