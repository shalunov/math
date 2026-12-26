import Lean.CoreM
import Lean.Replay
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `IU841Boundary}, {module := `IU841Ordered}] {} 0
  let audit ← importModules #[{module := `IU841Boundary}, {module := `IU841CommonTest}] {} 0
  let names : Array Name := #[`IU841.Link.paired,
    `IU841.Link.subsetExt,
    `IU841.Link.oddInjective,
    `IU841.Link.Paired.glue,
    `IU841.Link.boxExists,
    `IU841.Link.boxInside,
    `IU841.Link.boxRead,
    `IU841.Link.flipRight,
    `IU841.Link.boxHalf,
    `IU841.Link.boxMass,
    `IU841.Link.cylinderOrder,
    `IU841.Link.gridComm,
    `IU841.Link.levelBound,
    `IU841.Link.fiberExists,
    `IU841.Link.thickExists,
    `IU841.Link.thickMono,
    `IU841.Link.pairedAgree,
    `IU841.Link.openSection,
    `IU841.Link.largeSeq,
    `IU841.Link.openSectionBound,
    `IU841.Link.smallCover,
    `IU841.Link.heavyZero,
    `IU841.Link.heavySeq,
    `IU841.Link.goodTape,
    `IU841.Link.sections,
    `IU841.Link.tapeAnalysis,
    `IU841.Link.actualBasis,
    `IU841.Link.zeroOfNoHit,
    `IU841.Link.simultaneousScore,
    `IU841.Link.commonTest,
    `IU841.Link.attainedQuota]
  let mut delta : Std.HashMap Name ConstantInfo := {}
  for (n,ci) in audit.constants.map₁ do
    if (base.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unexpected declaration {n}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"extra axiom {n}")
      delta := delta.insert n ci
  for n in names do
    if !delta.contains n then throw (IO.userError s!"missing new theorem {n}")
  IO.println "Base IU841Boundary, IU841Ordered. New imports IU841Boundary, IU841CommonTest."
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

