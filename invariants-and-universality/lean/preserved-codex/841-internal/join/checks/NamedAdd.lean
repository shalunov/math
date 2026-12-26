import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU841Boundary}, {module := `IU841CommonTest}] {} 0
  let audit ← importModules #[{module := `IU841Boundary}, {module := `IU841IntegralAdd}] {} 0
  let names : Array Name := #[`IU841.Link.aboveExists,
    `IU841.Link.aboveRead,
    `IU841.Link.countsExist,
    `IU841.Link.Counts.iffAt,
    `IU841.Link.beforeTrace,
    `IU841.Link.bumpStep,
    `IU841.Link.bumpSum,
    `IU841.Link.cappedAt,
    `IU841.Link.capExists,
    `IU841.Link.traceCost,
    `IU841.Link.capStep,
    `IU841.Link.countsAdd,
    `IU841.Link.digitFunction,
    `IU841.Link.digitCounts,
    `IU841.Link.countCompare,
    `IU841.Link.digitSumGraph,
    `IU841.Link.digitCarry,
    `IU841.Link.approxAdd,
    `IU841.Link.supAdd,
    `IU841.Link.integralAdd]
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (base.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  for n in names do
    if !delta.contains n then throw (IO.userError s!"missing new theorem {n}")
  IO.println "Base IU841Boundary, IU841CommonTest. New imports IU841Boundary, IU841IntegralAdd."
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

