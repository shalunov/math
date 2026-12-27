import SignedThreeLevels1639
open Lean in
run_cmd do
  let h := (← getEnv).header
  for m in h.modules, e in h.moduleData do
    let ss := String.intercalate "," (e.imports.toList.map fun z => z.module.toString)
    IO.println s!"{m.module}\t{ss}"
