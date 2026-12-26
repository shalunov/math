import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU841Boundary}, {module := `IU841RowInterval}] {} 0
  let audit ← importModules #[{module := `IU841Boundary}, {module := `IU841Ordered}] {} 0
  let names : Array Name := #[`IU841.Link.trackedLeTail,
    `IU841.Link.advance,
    `IU841.Link.sumBlock,
    `IU841.Link.successiveDiv,
    `IU841.Link.blockGain,
    `IU841.Link.finerGrid,
    `IU841.Link.finerLT,
    `IU841.Link.separatedIff,
    `IU841.Link.finerSeparation,
    `IU841.Link.layerGain,
    `IU841.Link.pointLayer,
    `IU841.Link.exactSup,
    `IU841.Link.strictLayerNull,
    `IU841.Link.valueMono,
    `IU841.Link.graphBinary,
    `IU841.Link.equalSections,
    `IU841.Link.ordered]
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (base.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  for n in names do
    if !delta.contains n then throw (IO.userError s!"missing new theorem {n}")
  IO.println "Base IU841Boundary, IU841RowInterval. New imports IU841Boundary, IU841Ordered."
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

