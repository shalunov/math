import Lean

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `JumpAudit}] {} 0
  let mods := env.header.moduleNames
  for h : i in [:mods.size] do
    let names := env.header.moduleData[i]!.imports.toList.map fun imp => toString imp.module
    IO.println s!"{i}\t{mods[i]}\t{String.intercalate "," names}"
