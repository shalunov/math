import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Internal324}] {} 0
  for m in env.header.moduleNames do
    IO.println s!"{m}\t{← findOLean m}"
