import Lean
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut seen : NameSet := {}
  let mut todo := #[`ForcedGuestAudit1795]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let p ← findOLean n
    let (data, _) ← readModuleData p
    let names := data.imports.map (·.module)
    IO.println s!"{n}\t{p}\t{String.intercalate "," (names.toList.map (·.toString))}"
    todo := todo ++ names
