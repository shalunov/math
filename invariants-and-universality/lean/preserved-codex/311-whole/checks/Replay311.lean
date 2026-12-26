import Lean.Replay
import Lean.Util.FoldConsts

open Lean

def audit311 (env : Kernel.Environment) (n : Name) : IO Unit := do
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
  IO.println s!"REPLAYED {n} checked {seen.size} constants, axioms {used}"

def main (args : List String) : IO Unit := do
  let [modules,names] := args | throw (IO.userError "expected modules file and theorem file")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `IU311InternalLocalSupport},
    {module := `IU311InternalOrdinalSequences}] {} (trustLevel := 0)
  let bare := env.toKernelEnv
  let mut all : Std.HashMap Name ConstantInfo := {}
  for s in (← IO.FS.lines modules) do
    let path ← findOLean s.toName
    let (md,_) ← readModuleData path
    IO.println s!"LOAD {s} constants {md.constants.size}"
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unsafe/partial {ci.name}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"new axiom {ci.name}")
      if (bare.find? ci.name).isSome then throw (IO.userError s!"shadowed {ci.name}")
      if let some prev := all[ci.name]? then
        unless prev == ci do throw (IO.userError s!"conflict {ci.name}")
      all := all.insert ci.name ci
  let ke ← bare.replay all
  for (n,_) in all do
    unless (ke.find? n).isSome do throw (IO.userError s!"not replayed {n}")
  IO.println s!"KERNEL verified {all.size} new constants"
  let targets ← IO.FS.lines names
  for s in targets do
    let n := s.toName
    let some (.thmInfo _) := all[n]? | throw (IO.userError s!"missing theorem {n}")
    audit311 ke n
  IO.println s!"PASS {targets.size} named theorems"
