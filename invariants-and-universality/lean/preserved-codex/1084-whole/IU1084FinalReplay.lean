import Lean.Replay

/-! Recheck IU1084Final from its actual imports. The names below are taken
directly from the #print axioms commands in the companion audit. -/
open Lean

def main (args : List String) : IO Unit := do
  let [auditFile] := args | throw <| IO.userError "pass the path of IU1084FinalAudit.lean"
  initSearchPath (← findSysroot)
  let path ← findOLean `IU1084Final
  IO.println s!"replaying {path}"
  let parts ← readModuleDataParts #[path]
  let some (part,_) := parts[0]? | throw <| IO.userError "empty olean"
  let env ← importModules part.imports {} 0
  for i in part.imports do IO.println s!"import {i.module}"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for n in part.constNames, info in part.constants do
    if info matches .axiomInfo _ then throw <| IO.userError s!"new axiom {n}"
    decls := decls.insert n info
  let base := env.toKernelEnv
  let checked ← base.replay decls
  let mut count := 0
  for line in (← IO.FS.lines auditFile) do
    if line.startsWith "#print axioms IU1084.Final." then
      let n := (line.drop "#print axioms ".length).toString.toName
      if (base.find? n).isSome then throw <| IO.userError s!"name collision {n}"
      let some (.thmInfo source) := decls[n]? | throw <| IO.userError s!"missing theorem {n}"
      let some (.thmInfo result) := checked.find? n | throw <| IO.userError s!"not replayed {n}"
      unless source == result do throw <| IO.userError s!"declaration mismatch {n}"
      IO.println s!"checked {n}"
      count := count + 1
  unless count == 54 do throw <| IO.userError s!"unexpected theorem count {count}"
  IO.println s!"PASS {count} named theorems"
