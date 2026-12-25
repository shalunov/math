import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Util.Path
open Lean

def loadProject (name : Name) : IO ModuleData := do
  let path ← findOLean name
  let mut paths := #[path]
  for level in [OLeanLevel.server,OLeanLevel.private] do
    let p := level.adjustFileName path
    if ← p.pathExists then paths := paths.push p
  let parts ← readModuleDataParts paths
  let some (data,_) := parts.back? | throw (IO.userError s!"No module data for {name}")
  return data

/-! Check the transitive project dependencies of the concrete algorithms
    and theorem statements and proofs. The base imports precede the
    project and cannot refer back to it. -/
abbrev Graph := Std.HashMap Name NameSet

def closure (g : Graph) (root : Name) : IO NameSet := do
  unless g.contains root do throw (IO.userError s!"Missing root {root}")
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut pending := [root]
  for _ in [:g.size+1] do
    let n :: rest := pending | break
    pending := rest
    for d in g[n]?.getD {} do
      if g.contains d && !seen.contains d then
        seen := seen.insert d
        pending := d :: pending
  unless pending.isEmpty do throw (IO.userError "Traversal incomplete")
  return seen

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut g : Graph := {}
  for a in args do
    let data ← loadProject a.toName
    for ci in data.constants do
      g := g.insert ci.name ci.getUsedConstantsAsSet
  let forbidden := [`Cube.Stat.select, `Cube.Stat.pmac, `Cube.Fit.RLP.fm, `Cube.Fit.RLP.solve,
    `Cube.Fit.Learner.reference, `Cube.Fit.volume_recovery, `Cube.Fit.cut_recovery]
  for n in forbidden do
    unless g.contains n do throw (IO.userError s!"Missing comparison target {n}")
  let denotation := [`Cube.Fit.Bounded.solveBlock, `Cube.Fit.Norm.compute, `Cube.Fit.Descent.run,
    `Cube.Fit.Norm.oracle, `Cube.Fit.separate, `Cube.Fit.Project.atoms, `Cube.Fit.Project.run]
  let counted := [`CubeRoot.Run.drive, `CubeRoot.Run.blockRun, `CubeRoot.Run.loop,
    `CubeRoot.Run.advance, `CubeRoot.Run.search, `Cube.Fit.Norm.facets,
    `Cube.Fit.Descent.select, `Cube.Fit.OracleCost.measured, `Cube.Fit.Project.step]
  let proofPath := [`Cube.Fit.Norm.oracle_spec, `Cube.Fit.Project.recover,
    `Cube.Stat.uniform_generalization, `CubeRoot.generalization, `CubeRoot.Run.executeR_spec,
    `CubeRoot.Run.executeQ_spec, `CubeRoot.Run.real_time, `CubeRoot.Run.bit_time]
  let experiments := [
    (`CubeRoot.fitReal,denotation),
    (`CubeRoot.fitRat,denotation),
    (`CubeRoot.Run.realProgram,`CubeRoot.Machine.readReal :: `CubeRoot.Run.executeR :: counted),
    (`CubeRoot.Run.bitProgram,`CubeRoot.Bits.read :: `CubeRoot.Bits.write ::
      `CubeRoot.Run.executeQ :: `Cube.Fit.Words.cost :: counted),
    (`CubeRoot.learning,denotation ++ counted ++ proofPath),
    (`CubeRoot.allSets,[`Cube.hitting_bound, `Cube.farkas]),
    (`CubeRoot.lowerBounds,[`CubeRoot.hardLearning, `CubeRoot.coverage_rate, `CubeRoot.sketch_rate,
      `Cube.Labels.exists_expansion, `Cube.Labels.training_lower])]
  for (root,required) in experiments do
    let s ← closure g root
    IO.println s!"Checking {root} ({s.toList.length} project dependencies including root)"
    for n in forbidden do
      if s.contains n then throw (IO.userError s!"Unexpected dependency {n}")
    for n in required do
      unless s.contains n do throw (IO.userError s!"Missing dependency {n}")
      IO.println s!"  uses {n}"
    IO.println "  excludes selector, choice-based PMAC, elimination solver, reference fit and volume/cut premises"
