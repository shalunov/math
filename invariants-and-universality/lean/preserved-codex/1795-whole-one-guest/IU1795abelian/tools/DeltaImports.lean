import Lean
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  for n in #[`ForcedOneGuest1795, `ExplicitCommutation1795, `AbelianPrime1795,
             `AbelianList1795, `ForcedAbelianGuest1795, `AbelianAudit1795] do
    let p ← findOLean n
    let (data, _) ← readModuleData p
    let names := data.imports.map (·.module)
    IO.println s!"{n}\t{p}\t{String.intercalate "," (names.toList.map (·.toString))}"
