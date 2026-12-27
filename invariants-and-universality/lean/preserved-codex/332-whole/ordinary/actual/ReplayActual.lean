import Lean.Environment
import Lean.Replay
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let old ← importModules #[{ module := `CountConnect }, { module := `IU311LiteralOrdinary },
    { module := `IU331ScottPalette }] {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut keys : Array Name := #[]
  for file in ["CountPad","CountPred","CountMixed","CountOrdinary"] do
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
  let d := `InvariantsUniversality.CountArity.Dock
  let b := d ++ `Bind
  let h := `InvariantsUniversality.HomogeneousHost
  for (nm, deps) in [(b ++ `countable_arity_ZFC,[b ++ `fixed_graph,b ++ `domain_borel]),
      (b ++ `fixed_graph,[h ++ `ScottPalette.fixed,h ++ `ScottPalette.reader_pair,
        h ++ `Scott.test_borel,d ++ `Ranked.connect,d ++ `Join.countable,
        b ++ `recursion,b ++ `first_equiv,b ++ `mixed]),
      (b ++ `mixed,[`IU311LiteralOrdinary.printed_3_1_1_ZFC,b ++ `observation,b ++ `locality,
        b ++ `core,b ++ `query_read,b ++ `shapePair]),
      (d ++ `Join.countable,[d ++ `HC.finish,d ++ `HC.original,d ++ `Join.unary]),
      (d ++ `Join.unary,[d ++ `Join.blocks]),
      (d ++ `HC.finish,[`InvariantsUniversality.CountArity.transfer])] do
    let some (.thmInfo t) := check.find? nm | throw (IO.userError s!"missing {nm}")
    for dep in deps do
      unless t.value.getUsedConstantsAsSet.contains dep do
        throw (IO.userError s!"missing {nm} -> {dep}")
      IO.println s!"{nm} -> {dep}"
  IO.println s!"Accepted {cs.size} new entries over CountConnect, IU311LiteralOrdinary, IU331ScottPalette. 0 skipped, 0 new axioms"
