import Lean

/- Read import headers from the final compiled dependency graph. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let e ← importModules #[{module := `IU8101CategoryDetection}] {}
  for mod in e.header.moduleNames, data in e.header.moduleData do
    let direct := String.intercalate "," (data.imports.toList.map fun i => toString i.module)
    IO.println s!"{mod}\t{direct}"
