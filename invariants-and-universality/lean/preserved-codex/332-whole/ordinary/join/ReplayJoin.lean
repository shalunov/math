import Lean.Replay
import Lean.Environment
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let old ← importModules #[{ module := `CountDock }] {}
  let #[(d,_)] ← readModuleDataParts #["CountJoin.olean"] | throw (IO.userError "module parts")
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut nt := 0
  for c in d.constants do
    if let .axiomInfo _ := c then throw (IO.userError s!"axiom {c.name}")
    if c.isUnsafe || c.isPartial || c.getUsedConstantsAsSet.contains `sorryAx ||
       (old.find? c.name).isSome || cs.contains c.name then
      throw (IO.userError s!"unsafe, partial, placeholder or duplicate {c.name}")
    if let .thmInfo _ := c then nt := nt + 1
    cs := cs.insert c.name c
  let checked ← old.toKernelEnv.replay cs
  for n in d.constNames do
    unless (checked.find? n).isSome do throw (IO.userError s!"missing {n}")
  unless cs.size == d.constNames.size do throw (IO.userError "incomplete")
  let root := `InvariantsUniversality.CountArity
  let j := root ++ `Dock.Join
  for (nm, deps) in [(`countable, [`Dock.HC.original, `Dock.HC.finish, `Dock.Join.unary,
      `Dock.Join.realize, `Dock.Join.listing_borel]), (`unary, [`Dock.Join.blocks]),
      (`realize, [`model_spec, `sizes])] do
    let some (.thmInfo info) := cs[j ++ nm]? | throw (IO.userError s!"missing {nm}")
    let used := info.value.getUsedConstantsAsSet
    for dep in deps do
      unless used.contains (root ++ dep) do throw (IO.userError s!"missing {nm} -> {dep}")
      IO.println s!"{j ++ nm} uses {root ++ dep}"
  let some oldFinish := old.find? (root ++ `Dock.HC.finish) | throw (IO.userError "missing finish")
  unless oldFinish.getUsedConstantsAsSet.contains (root ++ `transfer) do
    throw (IO.userError "missing CountMain receiver")
  IO.println s!"CountDock.HC.finish uses CountMain transfer"
  IO.println s!"CountJoin kernel OK: {cs.size} declarations, {nt} theorem entries, 0 skipped, 0 new axioms"
