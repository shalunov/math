import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU841Positive844}] {} 0
  let audit ← importModules #[{module := `IU841MissingMass}] {} 0
  let names : Array Name := #[`IU841.Link.identifyRestriction,
    `IU841.Link.tvWitness,
    `IU841.Link.sharpTV,
    `IU841.Link.discrepancyCeiling,
    `IU841.Link.restrictionExtrema,
    `IU841.Link.missingMass,
    `IU841_internal_missing_mass]
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (base.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  for n in names do
    if !delta.contains n then throw (IO.userError s!"missing new theorem {n}")
  IO.println "Base IU841Positive844. New import IU841MissingMass."
  IO.println s!"Stock kernel checking only {delta.size} new declarations and comparing {names.size} named proof terms"
  let checked ← base.toKernelEnv.replay delta
  for n in names do
    let some (.thmInfo expected) := audit.find? n | throw (IO.userError s!"No original theorem {n}")
    let some (.thmInfo actual) := checked.find? n | throw (IO.userError s!"No checked theorem {n}")
    unless expected.type == actual.type && expected.value == actual.value do
      throw (IO.userError s!"Type or proof expression mismatch at {n}")
    IO.println s!"Stock kernel accepted exact imported type and proof {n}"
