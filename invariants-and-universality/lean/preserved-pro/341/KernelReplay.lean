import Lean.Replay
import Lean.Environment

open Lean

/-- Recheck each compiled project module in topological order, starting with
    the external dependencies alone. Project objects are read as data. -/
def main (args : List String) : IO Unit := do
  let [folder] := args | throw (IO.userError "Pass the directory containing project objects")
  initSearchPath (← findSysroot)
  let roots ← IO.FS.lines "stock.txt"
  let imports : Array Import := (roots.push "Lean.Elab.Tactic.Omega").map fun s => {module := s.toName}
  let base ← importModules imports {}
  let mut env := base.toKernelEnv
  let mut checked := 0
  let mut theorems := 0
  let mut skipped := 0
  let lines ← IO.FS.lines "order"
  unless lines.size == 490 do throw (IO.userError "Incomplete module order")
  for line in lines do
    let [idx, mod] := line.splitOn " " | throw (IO.userError line)
    let f := System.FilePath.mk folder / (mod ++ ".olean")
    let parts ← readModuleDataParts #[f]
    let some (data, _) := parts[0]? | throw (IO.userError mod)
    let mut batch : Std.HashMap Name ConstantInfo := {}
    for n in data.constNames, ci in data.constants do
      if let .axiomInfo _ := ci then throw (IO.userError s!"Unexpected project axiom {n}")
      if ci.isUnsafe || ci.isPartial then
        if let .thmInfo _ := ci then throw (IO.userError s!"Skipped theorem {n}")
        IO.println s!"Skipped {mod} {n}"
        skipped := skipped + 1
      else
        checked := checked + 1
        if let .thmInfo _ := ci then theorems := theorems + 1
      batch := batch.insert n ci
    env ← env.replay batch
    for n in data.constNames, ci in data.constants do
      unless ci.isUnsafe || ci.isPartial do
        unless (env.find? n).isSome do throw (IO.userError s!"Missing declaration {n}")
    IO.println s!"{idx} {mod} {batch.size}"
  IO.println s!"Replayed {lines.size} modules. Safe constants {checked}, theorem constants {theorems}, unsafe or partial constants skipped by Lean.Replay {skipped}. Project axioms 0."
