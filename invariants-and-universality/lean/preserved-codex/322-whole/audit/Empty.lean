import Lean.Environment
import Lean.Replay

/-! Read every target and every declaration used by their types or bodies.
Replay this entire transitive closure with no imported kernel base. -/
open Lean

def main (args : List String) : IO Unit := do
  let [order] := args | throw (IO.userError "missing order")
  initSearchPath (← findSysroot)
  let mods ← IO.FS.lines order
  let some root := mods.back? | throw (IO.userError "empty order")
  let source ← importModules #[{module:=root.toName}] {} 0
  let mut work : Array Name := #[]
  let mut targets : Array Name := #[]
  for m in mods do
    let some idx := source.getModuleIdx? m.toName | throw (IO.userError m)
    let data := source.header.moduleData[idx.toNat]!
    unless data.constNames == data.constants.map (·.name) do throw (IO.userError "inventory")
    IO.println s!"{m}: {data.constNames.size} constants"
    for n in data.constNames do
      unless source.getModuleIdxFor? n == some idx do throw (IO.userError s!"owner {n}")
      targets := targets.push n
      work := work.push n
  let mut batch : Std.HashMap Name ConstantInfo := {}
  let mut axioms := #[]
  let mut edges := 0
  while let some n := work.back? do
    work := work.pop
    if batch.contains n then continue
    let some ci := source.find? n | throw (IO.userError s!"unknown {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unsafe or partial {n}")
    if let .axiomInfo _ := ci then
      unless #[`propext,`Classical.choice,`Quot.sound].contains n do
        throw (IO.userError s!"unexpected axiom {n}")
      axioms := axioms.push n
    batch := batch.insert n ci
    for k in ci.getUsedConstantsAsSet do
      edges := edges+1
      work := work.push k
    if let .inductInfo ind := ci then
      work := work ++ ind.ctors.toArray ++ ind.all.toArray
    if let .quotInfo _ := ci then work := work ++ #[`Quot,`Eq]
  let base ← mkEmptyEnvironment
  for (n,_) in batch do
    if (base.find? n).isSome then throw (IO.userError s!"already present {n}")
  IO.println s!"Fresh closure {batch.size} declarations, {edges} references. Axioms {axioms}."
  let env ← base.toKernelEnv.replay batch
  for (n,ci) in batch do
    let some checked := env.find? n | throw (IO.userError s!"missing {n}")
    unless checked.type == ci.type do throw (IO.userError s!"type mismatch {n}")
  for n in targets do
    unless (env.find? n).isSome do throw (IO.userError s!"missing target {n}")
  IO.println s!"From empty: {targets.size} targets verified, skipped 0, missing 0. All {batch.size} types checked."
