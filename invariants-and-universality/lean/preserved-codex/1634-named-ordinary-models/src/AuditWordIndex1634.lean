import WordIndex1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.fresh_in_pool
#print axioms IU1634.Internal.fresh_in_pool
#check @IU1634.Internal.reserve_exists
#print axioms IU1634.Internal.reserve_exists
#check @IU1634.Internal.switch_dense
#print axioms IU1634.Internal.switch_dense
#check @IU1634.Internal.words_exist
#print axioms IU1634.Internal.words_exist
#check @IU1634.Internal.word_separation
#print axioms IU1634.Internal.word_separation
#check @IU1634.Internal.plain_lower
#print axioms IU1634.Internal.plain_lower
#check @IU1634.Internal.plain_power
#print axioms IU1634.Internal.plain_power
#check @IU1634.Internal.plain_arithmetic
#print axioms IU1634.Internal.plain_arithmetic
open Lean
run_cmd do
  let localModules := [`FreshRows1634, `ReserveRows1634, `ThinSwitch1634, `LockedWords1634, `WordIndex1634]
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
