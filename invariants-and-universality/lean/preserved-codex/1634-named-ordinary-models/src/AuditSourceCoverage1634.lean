import SourceCoverage1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.source_step
#print axioms IU1634.Internal.source_step
#check @IU1634.Internal.Tier.grow
#print axioms IU1634.Internal.Tier.grow
#check @IU1634.Internal.high_stamp
#print axioms IU1634.Internal.high_stamp
#check @IU1634.Internal.put_stamp
#print axioms IU1634.Internal.put_stamp
#check @IU1634.Internal.cover_sources
#print axioms IU1634.Internal.cover_sources
#check @IU1634.Internal.signed_universal
#print axioms IU1634.Internal.signed_universal
open Lean
run_cmd do
  let localModules := [`SingleColumn1634, `FreshPoint1634, `HighStamp1634, `SourceCoverage1634]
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
