import NativeCertificates1634
import NativeMatches1634
import NativeExtensionality1634
import NativeForces1634
import QuotientSchemes1634
import NativeFoundation1634
import NativePower1634
import NativeFragment1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Native.coinduct
#print axioms IU1634.Native.coinduct
#check @IU1634.Native.link_iff
#print axioms IU1634.Native.link_iff
#check @IU1634.Native.extensional
#print axioms IU1634.Native.extensional
#check @IU1634.Native.forcesDP
#print axioms IU1634.Native.forcesDP
#check @IU1634.Native.separation
#print axioms IU1634.Native.separation
#check @IU1634.Native.replacement
#print axioms IU1634.Native.replacement
#check @IU1634.Native.foundation
#print axioms IU1634.Native.foundation
#check @IU1634.Native.power_spec
#print axioms IU1634.Native.power_spec
#check @IU1634.Native.fragment
#print axioms IU1634.Native.fragment
#check @IU1634.Native.ground_fragments
#print axioms IU1634.Native.ground_fragments
open Lean
run_cmd do
  let localModules := [`NativeCertificates1634, `NativeMatches1634, `NativeExtensionality1634, `NativeForces1634, `QuotientSchemes1634, `NativeFoundation1634, `NativePower1634, `NativeFragment1634]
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

