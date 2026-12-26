import Lean.Replay
import Lean.Environment

/-! Adapted from preserved-pro/341/KernelReplay.lean. Load direct outside
imports as the base, then replay only the new project modules. Fail on any
project axiom, unsafe declaration, partial declaration, or missing constant. -/
open Lean

def main (args : List String) : IO Unit := do
  let [rootsFile,orderFile] := args | throw (IO.userError "Expected imports and order")
  initSearchPath (← findSysroot)
  let roots ← IO.FS.lines rootsFile
  let imports : Array Import := roots.map fun s => {module := s.toName}
  let base ← importModules imports {}
  let mut env := base.toKernelEnv
  let mut checked := 0
  let mut theorems := 0
  let lines ← IO.FS.lines orderFile
  if lines.isEmpty then throw (IO.userError "Empty replay")
  for mod in lines do
    let f := System.FilePath.mk (mod ++ ".olean")
    let parts ← readModuleDataParts #[f]
    let some (data, _) := parts[0]? | throw (IO.userError mod)
    let mut batch : Std.HashMap Name ConstantInfo := {}
    let mut num := 0
    for n in data.constNames, ci in data.constants do
      if let .axiomInfo _ := ci then throw (IO.userError s!"Project axiom {n}")
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Skipped constant {n}")
      if (env.find? n).isSome then throw (IO.userError s!"Already loaded {n}")
      if let .thmInfo _ := ci then num := num + 1
      batch := batch.insert n ci
    if num == 0 then throw (IO.userError s!"No theorems in {mod}")
    env ← env.replay batch
    for n in data.constNames do
      unless (env.find? n).isSome do throw (IO.userError s!"Missing declaration {n}")
    IO.println s!"{mod} checked {batch.size} constants, {num} theorems"
    checked := checked + batch.size
    theorems := theorems + num
  IO.println s!"Replayed {lines.size} modules. Constants {checked}, theorems {theorems}, skipped 0, project axioms 0."
