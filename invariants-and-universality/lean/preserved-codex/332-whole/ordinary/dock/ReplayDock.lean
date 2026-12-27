import Lean.Replay
import Lean.Environment
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let old ← importModules #[{ module := `CountMain }] {}
  let prev := `InvariantsUniversality.CountArity.transfer
  let some (.thmInfo _) := old.find? prev | throw (IO.userError "missing transfer")
  let #[(d,_)] ← readModuleDataParts #["CountDock.olean"] | throw (IO.userError "module")
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut ts := 0
  for c in d.constants do
    if let .axiomInfo _ := c then throw (IO.userError s!"axiom {c.name}")
    if c.isUnsafe || c.isPartial || c.getUsedConstantsAsSet.contains `sorryAx ||
       (old.find? c.name).isSome || cs.contains c.name then
      throw (IO.userError s!"skip, placeholder or duplicate {c.name}")
    if let .thmInfo _ := c then ts := ts + 1
    cs := cs.insert c.name c
  let e ← old.toKernelEnv.replay cs
  for n in d.constNames do
    unless (e.find? n).isSome do throw (IO.userError s!"missing {n}")
  if ts == 0 || cs.size != d.constNames.size then throw (IO.userError "incomplete")
  let some finish := cs[`InvariantsUniversality.CountArity.Dock.HC.finish]? |
    throw (IO.userError "missing finish")
  unless finish.getUsedConstantsAsSet.contains prev do throw (IO.userError "no old receiver")
  IO.println s!"CountMain imported. HC.finish directly uses {prev}"
  IO.println s!"CountDock kernel OK: {cs.size} declarations, {ts} theorem entries, 0 skipped, 0 new axioms"
