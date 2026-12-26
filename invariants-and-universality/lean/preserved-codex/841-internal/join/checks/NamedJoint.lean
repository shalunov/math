import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU841Boundary}, {module := `IU841IntegralAdd}] {} 0
  let audit ← importModules #[{module := `IU841Boundary}, {module := `IU841JointLaw}] {} 0
  let names : Array Name := #[`IU841.Link.shortIff,
    `IU841.Link.eventualClose,
    `IU841.Link.missSets,
    `IU841.Link.vanishMiss,
    `IU841.Link.missesShift,
    `IU841.Link.integralLimit,
    `IU841.Link.Coordinates.transpose,
    `IU841.Link.sectionsBinary,
    `IU841.Link.jointBinary,
    `IU841.Link.readsUnique,
    `IU841.Link.ReadsSections.unique,
    `IU841.Link.jointUnique,
    `IU841.Link.jointExists,
    `IU841.Link.smallBelow,
    `IU841.Link.readsMono,
    `IU841.Link.jointMono,
    `IU841.Link.jointAdd,
    `IU841.Link.sectionSeries,
    `IU841.Link.risingSections,
    `IU841.Link.jointLaw,
    `IU841.Link.jointCuts]
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (base.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  for n in names do
    if !delta.contains n then throw (IO.userError s!"missing new theorem {n}")
  IO.println "Base IU841Boundary, IU841IntegralAdd. New imports IU841Boundary, IU841JointLaw."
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

