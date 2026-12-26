import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU841Boundary}, {module := `IU841JointLaw}] {} 0
  let audit ← importModules #[{module := `IU841Boundary}, {module := `IU841SquareExchange}] {} 0
  let names : Array Name := #[`IU841.Link.pulseSum,
    `IU841.Link.pulseApprox,
    `IU841.Link.gridShare,
    `IU841.Link.pulseOuter,
    `IU841.Link.pulseInner,
    `IU841.Link.Rectangle.transpose,
    `IU841.Link.rectanglePulse,
    `IU841.Link.rectangleMatch,
    `IU841.Link.pairedIndices,
    `IU841.Link.projectGraph,
    `IU841.Link.squareChart,
    `IU841.Link.SquareChart.glue,
    `IU841.Link.prefixEquiv,
    `IU841.Link.cylinderSplit,
    `IU841.Link.probabilitySmall,
    `IU841.Link.jointExchange,
    `IU841.Link.squareExchange]
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (base.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  for n in names do
    if !delta.contains n then throw (IO.userError s!"missing new theorem {n}")
  IO.println "Base IU841Boundary, IU841JointLaw. New imports IU841Boundary, IU841SquareExchange."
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

