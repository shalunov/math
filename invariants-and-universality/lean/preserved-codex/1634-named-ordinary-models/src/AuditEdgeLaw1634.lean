import EdgeLaw1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.raw_space
#print axioms IU1634.Internal.raw_space
#check @IU1634.Internal.EarlySign.sound
#print axioms IU1634.Internal.EarlySign.sound
#check @IU1634.Internal.early_in
#print axioms IU1634.Internal.early_in
#check @IU1634.Internal.signed_tests_in
#print axioms IU1634.Internal.signed_tests_in
#check @IU1634.Internal.edge_book_iff
#print axioms IU1634.Internal.edge_book_iff
#check @IU1634.Internal.edge_book_lower
#print axioms IU1634.Internal.edge_book_lower
#check @IU1634.Internal.GView.pair_rule
#print axioms IU1634.Internal.GView.pair_rule
open Lean
run_cmd do
  let localModules := [`RawSpace1634, `EarlySigns1634, `SignedTests1634, `CoupleRule1634, `EdgeLaw1634]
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
