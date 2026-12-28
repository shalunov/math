import Refutation1634
import Henkin1634
import TermModel1634
import Codes1634
import ZFCSyntax1634
import ProofGround1634
import LMSWLanguage1634
import OutcomeCodes1634
import Lean.Util.CollectAxioms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
#check @IU1634.Syntax.con_iff
#print axioms IU1634.Syntax.con_iff
#check @IU1634.Syntax.con_zfc
#print axioms IU1634.Syntax.con_zfc
#check @IU1634.Syntax.gch_syntactic
#print axioms IU1634.Syntax.gch_syntactic
#check @IU1634.Syntax.proof_ground
#print axioms IU1634.Syntax.proof_ground
#check @IU1634.Syntax.printed_b_iff
#print axioms IU1634.Syntax.printed_b_iff
#check @IU1634.Syntax.four_iff
#print axioms IU1634.Syntax.four_iff
open Lean
run_cmd do
  let localModules := [`Refutation1634, `Henkin1634, `TermModel1634, `Codes1634, `ZFCSyntax1634, `ProofGround1634, `LMSWLanguage1634, `OutcomeCodes1634]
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

