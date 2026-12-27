import Lean.CoreM
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `E2Inherited}] {} 0
  for m in env.header.moduleNames do
    IO.println m
