import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU841ChangeTape}] {} 0
  let audit ← importModules #[{module := `IU841Boundary}, {module := `IU841RowInterval}] {} 0
  let names : Array Name := #[`IU841.Link.sumBound,
    `IU841.Link.lowerFinite,
    `IU841.Link.functionIntegral,
    `IU841.Link.integrateSections,
    `IU841.Link.rows,
    `IU841.Link.cols,
    `IU841.Link.doubled,
    `IU841.Link.unitIntegral,
    `IU841.Link.constBoundary,
    `IU841.Link.atZeroOne,
    `IU841.Link.squareBoundary,
    `IU841.Link.start,
    `IU841.Link.extendRun,
    `IU841.Link.runAgrees,
    `IU841.Link.sumTrace,
    `IU841.Link.sumsExist,
    `IU841.Link.trackedAdd,
    `IU841.Link.trackedConst,
    `IU841.Link.trackBound,
    `IU841.Link.Sums.mono,
    `IU841.Link.sumLe,
    `IU841.Link.layers,
    `IU841.Link.Layers.eval,
    `IU841.Link.Layers.mass,
    `IU841.Link.lowerAt,
    `IU841.Link.shiftDetermined,
    `IU841.Link.lowerValue,
    `IU841.Link.approxLe,
    `IU841.Link.valueLe,
    `IU841.Link.borelNull,
    `IU841.Link.nullFamily,
    `IU841.Link.zeroLayer,
    `IU841.Link.rowNull,
    `IU841.Link.trackEq,
    `IU841.Link.wholeNumbers,
    `IU841.Link.pulse,
    `IU841.Link.pulseLayers,
    `IU841.Link.constProb,
    `IU841.Link.repeatedGrid,
    `IU841.Link.averageGrid,
    `IU841.Link.averageConst,
    `IU841.Link.sumsAdd,
    `IU841.Link.measureGap,
    `IU841.Link.integralLawGap,
    `IU841.Link.colInterval,
    `IU841.Link.trackedReindex,
    `IU841.Link.twiceDiv,
    `IU841.Link.layerIff,
    `IU841.Link.layerSub,
    `IU841.Link.refineStep,
    `IU841.Link.mesh,
    `IU841.Link.valueLeLate,
    `IU841.Link.sumShift,
    `IU841.Link.approxShift,
    `IU841.Link.digitGap,
    `IU841.Link.approxGap,
    `IU841.Link.integralPointGap,
    `IU841.Link.rowInterval]
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (base.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  for n in names do
    if !delta.contains n then throw (IO.userError s!"missing new theorem {n}")
  IO.println "Base IU841ChangeTape. New imports IU841Boundary, IU841RowInterval."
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

