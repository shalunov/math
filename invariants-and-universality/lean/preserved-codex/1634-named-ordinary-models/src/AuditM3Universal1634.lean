import M3Universal1634
import Lean.Util.CollectAxioms
set_option warningAsError true
set_option autoImplicit false
set_option relaxedAutoImplicit false
#check @IU1634.Internal.sequences_in_continuum
#print axioms IU1634.Internal.sequences_in_continuum
#check @IU1634.Internal.profile_exists
#print axioms IU1634.Internal.profile_exists
#check @IU1634.Internal.Tags.label_func
#print axioms IU1634.Internal.Tags.label_func
#check @IU1634.Internal.four_agree
#print axioms IU1634.Internal.four_agree
#check @IU1634.Internal.universal_from_addresses
#print axioms IU1634.Internal.universal_from_addresses
#check @IU1634.Internal.four_in_extension
#print axioms IU1634.Internal.four_in_extension
#check @IU1634.Internal.prep_universal
#print axioms IU1634.Internal.prep_universal
#check @IU1634.Internal.m3_universal
#print axioms IU1634.Internal.m3_universal
#check @IU1634.Internal.lmsw56a
#print axioms IU1634.Internal.lmsw56a
#check @IU1634.Internal.m3_model
#print axioms IU1634.Internal.m3_model
open Lean
run_cmd do
  let localModules := [`SequenceBits1634, `FaceProfile1634, `FaceTags1634, `DecodedTable1634, `FaceAgreement1634, `FourUniversal1634, `M3Universal1634]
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
