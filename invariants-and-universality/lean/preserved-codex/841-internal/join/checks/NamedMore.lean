import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU841Choice}, {module := `IU841ZeroColumn}] {} 0
  let audit ← importModules #[{module := `IU841ChangeTape}] {} 0
  let names : Array Name := #[`IU841.Link.ratioIff,
    `IU841.Link.ratioSelf,
    `IU841.Link.ratioAdd,
    `IU841.Link.ratioLaw,
    `IU841.Link.ratioSmall,
    `IU841.Link.normalize,
    `IU841.Link.finiteOps,
    `IU841.Link.fairMass,
    `IU841.Link.flipInvariant,
    `IU841.Link.branchEqual,
    `IU841.Link.subInvariant,
    `IU841.Link.coordinateIndex,
    `IU841.Link.projectMass,
    `IU841.Link.inverseCodes,
    `IU841.Link.coordinate,
    `IU841.Link.sameLower,
    `IU841.Link.changeTape]
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (base.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  for n in names do
    if !delta.contains n then throw (IO.userError s!"missing new theorem {n}")
  IO.println "Base IU841Choice, IU841ZeroColumn. New import IU841ChangeTape."
  IO.println s!"Stock kernel checking only {delta.size} new declarations and comparing {names.size} named proof terms"
  let checked ← base.toKernelEnv.replay delta
  for n in names do
    let some (.thmInfo expected) := audit.find? n | throw (IO.userError s!"No original theorem {n}")
    let some (.thmInfo actual) := checked.find? n | throw (IO.userError s!"No checked theorem {n}")
    unless expected.type == actual.type && expected.value == actual.value do
      throw (IO.userError s!"Type or proof expression mismatch at {n}")
    IO.println s!"Stock kernel accepted exact imported type and proof {n}"
  if checked.find? `IU841_internal_missing_mass |>.isSome then
    throw (IO.userError "Unexpected whole declaration")
  IO.println "IU841_internal_missing_mass absent"

