import Lean.Replay
import Lean.Util.FoldConsts
open Lean

def audit311 (env : Kernel.Environment) (n : Name) : IO Unit := do
  let mut todo := [n]
  let mut seen : Std.HashSet Name := {}
  let mut used := #[]
  repeat
    match todo with
    | [] => break
    | k :: ks =>
      todo := ks
      if seen.contains k then continue
      seen := seen.insert k
      let some ci := env.find? k | throw (IO.userError s!"missing {k}")
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unsafe {k}")
      if let .axiomInfo _ := ci then
        unless [`propext,`Quot.sound,`Classical.choice].contains k do
          throw (IO.userError s!"extra axiom {k}")
        used := used.push k
      for dep in ci.getUsedConstantsAsSet do todo := dep :: todo
  IO.println s!"AUDIT {n} dependencies={seen.size} axioms={used}"

def main (args : List String) : IO Unit := do
  let [modules,names] := args | throw (IO.userError "expected module list and endpoint list")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `IU823Interpret}, {module := `J821Category}] {} (trustLevel := 0)
  let bare := env.toKernelEnv
  let mut all : Std.HashMap Name ConstantInfo := {}
  for s in (← IO.FS.lines modules) do
    let m := s.toName
    let path ← findOLean m
    let (md,_) ← readModuleData path
    IO.println s!"INPUT {m} constants={md.constants.size}"
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unreplayable {ci.name}")
      if let .axiomInfo _ := ci then throw (IO.userError s!"axiom {ci.name}")
      if (bare.find? ci.name).isSome then throw (IO.userError s!"in base {ci.name}")
      if let some prev := all[ci.name]? then
        unless prev == ci do throw (IO.userError s!"duplicate {ci.name}")
      all := all.insert ci.name ci
  let ke ← bare.replay all
  for (n,_) in all do
    unless (ke.find? n).isSome do throw (IO.userError s!"replay missing {n}")
  IO.println s!"KERNEL {all.size} constants replayed from IU823Interpret + J821Category"
  for s in (← IO.FS.lines names) do
    let n := s.toName
    let some (.thmInfo _) := all[n]? | throw (IO.userError s!"not a theorem {n}")
    IO.println s!"REPLAYED {n}"
    audit311 ke n
