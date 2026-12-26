import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU841Boundary}, {module := `IU841SquareExchange}, {module := `IU844PosPart}] {} 0
  let audit ← importModules #[{module := `IU841Boundary}, {module := `IU841Positive844}] {} 0
  let names : Array Name := #[`IU841.Link.definable844,
    `IU841.Link.omega844,
    `IU841.Link.zf844,
    `IU841.Link.maps844,
    `IU841.Link.cantor844,
    `IU841.Link.quotient844,
    `IU841.Link.pref844,
    `IU841.Link.word844,
    `IU841.Link.open844,
    `IU841.Link.cylOpen844,
    `IU841.Link.contains844,
    `IU841.Link.borel844,
    `IU841.Link.borelDom844,
    `IU841.Link.player844,
    `IU841.Link.ad844,
    `IU841.Link.wordCodes844,
    `IU841.Link.decodeOpen844,
    `IU841.Link.coinTrace,
    `IU841.Link.CoinTrace.forward,
    `IU841.Link.CoinTrace.cyl,
    `IU841.Link.CoinTrace.unit,
    `IU841.Link.hitsSection844,
    `IU841.Link.sublawExchange,
    `IU841.Link.hitColumn,
    `IU841.Link.sublawTest,
    `IU841.Link.bridge844,
    `IU841.Link.power844,
    `IU841.Link.dyadic844,
    `IU841.Link.fair844,
    `IU841.Link.test844,
    `IU841.Link.rawZero844,
    `IU841.Link.represented844,
    `IU841.Link.positivePart,
    `IU841.Link.protectedInputs]
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (base.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  for n in names do
    if !delta.contains n then throw (IO.userError s!"missing new theorem {n}")
  IO.println "Base IU841Boundary, IU841SquareExchange, IU844PosPart. New imports IU841Boundary, IU841Positive844."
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

