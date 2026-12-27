import Lean.Environment
import Lean.Replay
import Lean.Util.FoldConsts
open Lean

def verifyRoot (env : Kernel.Environment) (n : Name) : IO Unit := do
  let mut todo := [n]
  let mut seen : Std.HashSet Name := {}
  let mut used : Array Name := #[]
  repeat
    match todo with
    | [] => break
    | k :: ks =>
      todo := ks
      if seen.contains k then continue
      seen := seen.insert k
      let some ci := env.find? k | throw (IO.userError s!"missing dependency {k}")
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unsafe/partial dependency {k}")
      if let .axiomInfo _ := ci then
        unless [`propext,`Quot.sound,`Classical.choice].contains k do
          throw (IO.userError s!"unapproved axiom {k}")
        used := used.push k
      for dep in ci.getUsedConstantsAsSet do
        todo := dep :: todo
  for name in [`IU311Internal.printed_canonical_3_1_1, `IU311Internal.Sections,
      `IU332AD.free_copy,`IU332AD.actual_list,`IU332AD.uniform,`IU332AD.rank_lt,
      `IU332AD.every_copy,`IU332AD.chain_X,`IU332AD.read_bit,`IU332AD.bit_paths,
      `IU332AD.pigeon,`IU332AD.lift_exists,`IU332AD.postcompose,`IU332AD.cantor_onto_X] do
    unless seen.contains name do throw (IO.userError s!"unused {name}")
    IO.println s!"{n} depends on {name}"
  IO.println s!"{n} closure {seen.size} constants, axioms {used}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let old ← importModules #[{module := `IU311Whole}] {} (trustLevel := 0)
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut keys : Array Name := #[]
  for file in (← IO.FS.lines "pins/new.txt") do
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
  let names ← IO.FS.lines "pins/named.txt"
  for s in names do
    let n := s.toName
    let some (.thmInfo _) := cs[n]? | throw (IO.userError s!"missing theorem {n}")
    IO.println s!"KERNEL {n}"
  verifyRoot check `IU332AD.countable_arity_AD
  IO.println s!"Accepted {cs.size} new declarations, {names.size} named theorems. 0 skipped. 0 new axioms."
