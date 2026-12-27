import Lean.Environment
import Lean.Replay
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let old ← importModules #[{ module := `CountJoin }] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut keys : Array Name := #[]
  for file in ["CountChart","CountCollapse","CountRanks","CountAlign","CountConnect"] do
    let #[(d,_)] ← readModuleDataParts #[file ++ ".olean"] | throw (IO.userError file)
    let mut n := 0
    for c in d.constants do
      if let .axiomInfo _ := c then throw (IO.userError s!"axiom {c.name}")
      if c.isUnsafe || c.isPartial || c.getUsedConstantsAsSet.contains `sorryAx ||
          (old.find? c.name).isSome || cs.contains c.name then
        throw (IO.userError s!"unsafe, partial, placeholder or duplicate {c.name}")
      if let .thmInfo _ := c then n := n + 1
      cs := cs.insert c.name c
    unless d.constNames.size == d.constants.size && n > 0 do throw (IO.userError "empty")
    keys := keys ++ d.constNames
    IO.println s!"{file}: {d.constants.size} declarations, {n} theorem entries"
  let check ← old.toKernelEnv.replay cs
  unless keys.size == cs.size do throw (IO.userError "wrong count")
  for k in keys do
    unless (check.find? k).isSome && cs.contains k do throw (IO.userError s!"missing {k}")
  let root := `InvariantsUniversality.CountArity.Dock
  for (nm, deps) in [(`Ranked.connect,[`Ranked.project,`Ranked.narrow,`Ranked.sameHost,
      `Ranked.levelSub,`Ranked.pair]), (`Ranked.sameHost,[`Graph.actual,`Ranked.roots]),
      (`Ranked.narrow,[`flagThin,`Ranked.send]), (`Graph.actual,[`Chart.reader,`Chart.tests,`Chart.pulled]),
      (`Ranked.levelSub,[`Ranked.wordEq,`Graph.subset]), (`Ranked.wordEq,[`Ranked.moves]),
      (`Ranked.pair,[`Ranked.agree,`Ranked.finiteSub])] do
    let some (.thmInfo t) := cs[root ++ nm]? | throw (IO.userError s!"missing {nm}")
    for dep in deps do
      unless t.value.getUsedConstantsAsSet.contains (root ++ dep) do
        throw (IO.userError s!"missing {nm} -> {dep}")
      IO.println s!"{nm} -> {dep}"
  IO.println s!"Accepted {cs.size} new entries over CountJoin, 0 skipped, 0 new axioms"
