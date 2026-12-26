import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let stock ← importModules #[{module := `Mathlib.ModelTheory.Graph},
    {module := `Mathlib.ModelTheory.Definability}] {} 0
  let audit ← importModules #[{module := `IU841Selection}] {} 0
  let name := `IU841.Data.remaining
  let some (.thmInfo expected) := audit.find? name
    | throw (IO.userError "Missing conditional theorem")
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (stock.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  if !delta.contains name then throw (IO.userError "Theorem missing from delta")
  IO.println s!"Checking {name} with {delta.size} new declarations against the two stock imports"
  let checked ← stock.toKernelEnv.replay delta
  let some (.thmInfo actual) := checked.find? name
    | throw (IO.userError "No replayed declaration")
  unless expected.type == actual.type && expected.value == actual.value do
    throw (IO.userError "Type or proof expression mismatch")
  IO.println s!"Stock kernel accepted the original imported type and proof of {name}"
  if checked.find? `IU841_internal_missing_mass |>.isSome then
    throw (IO.userError "Unexpected whole declaration")
  IO.println "Whole endpoint absent"
