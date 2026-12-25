import ReplacingClasses

/-! Read the loaded environment and report the checked endpoints. -/

#check IU.Ch5.replacing_classes
#check IU.Ch5.replacing_classes_single
#check IU.Ch5.original_comparison
#print axioms IU.Ch5.replacing_classes
#print axioms IU.Ch5.replacing_classes_single
#print axioms IU.Ch5.original_comparison
#print axioms IU.Ch5.Reference.inside
#print axioms IU.Ch5.Chosen.theory
#print axioms IU.Ch5.ClassModel

open Lean in
run_cmd do
  let hdr := (← getEnv).header
  let mut rows := #[]
  for mod in hdr.modules, dat in hdr.moduleData do
    rows := rows.push (mod.module.toString ++ "\t" ++
      String.intercalate " " (dat.imports.toList.map fun i => i.module.toString))
  logInfo ("MODULES\n" ++ String.intercalate "\n" rows.toList)
