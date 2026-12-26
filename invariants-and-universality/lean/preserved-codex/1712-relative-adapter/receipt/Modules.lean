import IU1712Products
open Lean
run_cmd do
  let env ← getEnv
  for n in env.header.moduleNames, d in env.header.moduleData do
    let file ← findOLean n
    let names := d.imports.toList.map (fun x => x.module.toString)
    IO.println s!"{n}\t{file}\t{String.intercalate "," names}"
