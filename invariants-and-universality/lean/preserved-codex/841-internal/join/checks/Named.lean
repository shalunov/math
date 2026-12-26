import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU841Selection}, {module := `IURawComparisons842},
    {module := `IU822FairExistence}] {} 0
  let audit ← importModules #[{module := `IU841Choice}, {module := `IU841ZeroColumn}] {} 0
  let names : Array Name := #[`IU841.Link.eDef,
    `IU841.Link.memDef,
    `IU841.Link.scheme,
    `IU841.Link.zf842,
    `IU841.Link.zf822,
    `IU841.Link.omega822,
    `IU841.Link.hist822,
    `IU841.Link.binary822,
    `IU841.Link.graph822,
    `IU841.Link.strategy822,
    `IU841.Link.ad822,
    `IU841.Link.ad842,
    `IU841.Link.quotient842,
    `IU841.Link.chart,
    `IU841.Link.borF,
    `IU841.Link.borG,
    `IU841.Link.compactF,
    `IU841.Link.imageF,
    `IU841.Link.lawF,
    `IU841.Link.lawG,
    `IU841.Link.rep842,
    `IU841.Link.comparison842,
    `IU841.Link.matchIff,
    `IU841.Link.matchOrder,
    `IU841.Link.matchPlus,
    `IU841.Link.toCuts,
    `IU841.Link.fromCuts,
    `IU841.Link.Coupled.law,
    `IU841.Link.Coupled.prob,
    `IU841.Link.Coupled.order,
    `IU841.Link.Coupled.rep,
    `IU841.Link.comparison,
    `IU841.Link.compactAvoidance,
    `IU841.Link.bor822,
    `IU841.Link.coinLaw,
    `IU841.Link.coinProb,
    `IU841.Link.rationalGrid,
    `IU841.Link.coinCompletion,
    `IU841.Link.fair,
    `IU841.Link.epsilons,
    `IU841.Link.chooseCodes,
    `IU841.Link.split,
    `IU841.Link.completion,
    `IU841.Link.regularity,
    `IU841.Link.numeric,
    `IU841.Link.addition,
    `IU841.Link.budgets,
    `IU841.Link.ideals,
    `IU841.Link.verticalNull,
    `IU841.Link.countableNull,
    `IU841.Link.colZero,
    `IU841.Link.restrict,
    `IU841.Link.subtract,
    `IU841.Link.scaleRep,
    `IU841.Link.scaleMono,
    `IU841.Link.addRep,
    `IU841.Link.sameMass,
    `IU841.Link.sumMono,
    `IU841.Link.cancel,
    `IU841.Link.numZero,
    `IU841.Link.unitBound]
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (base.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  for n in names do
    if !delta.contains n then throw (IO.userError s!"missing new theorem {n}")
  IO.println "Base IU841Selection, IURawComparisons842, IU822FairExistence. New imports IU841Choice, IU841ZeroColumn."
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

