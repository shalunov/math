import Corollary512
import OneRealization

/-! Read only the loaded declarations and the recorded direct imports. -/

#print IU.Ch5.Pass
#print IU.Ch5.Classes
#print IU.Ch5.Classes.theoryAt
#print IU.Ch5.NatIso
#print IU.Ch5.NatModel
#check IU.Ch5.Marker.marker
#check IU.Ch5.standardModels
#check IU.Ch5.table_sigma
#check IU.Ch5.one_realization
#check IU.Ch5.successor_step
#check IU.Ch5.limit_step
#check IU.Ch5.ind_test
#check IU.Ch5.ind_test_extension

#print axioms IU.Ch5.Marker.marker
#print axioms IU.Ch5.standardModels
#print axioms IU.Ch5.table_sigma
#print axioms IU.Ch5.Pass
#print axioms IU.Ch5.one_realization
#print axioms IU.Ch5.successor_step
#print axioms IU.Ch5.limit_step
#print axioms IU.Ch5.ind_test
#print axioms IU.Ch5.ind_test_extension

open Lean in
run_cmd do
  let hdr := (← getEnv).header
  let mut rows := #[]
  for mod in hdr.modules, dat in hdr.moduleData do
    rows := rows.push (mod.module.toString ++ "\t" ++
      String.intercalate " " (dat.imports.toList.map fun i => i.module.toString))
  logInfo ("MODULES\n" ++ String.intercalate "\n" rows.toList)
