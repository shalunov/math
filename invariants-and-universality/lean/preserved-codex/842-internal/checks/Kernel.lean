import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Environment

open Lean

def closure (all : Std.HashMap Name ConstantInfo) (roots : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut visited : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    let some c := all[n]? | throw (IO.userError s!"missing {n}")
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"unsafe or partial {n}")
    visited := visited.insert n c
    match c with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"unexpected axiom {n}")
      IO.println s!"AXIOM {n}"
    | .inductInfo d => todo := todo ++ d.all.toArray
    | .quotInfo _ => todo := todo.push `Eq
    | _ => pure ()
    for k in c.getUsedConstantsAsSet do
      if !visited.contains k then todo := todo.push k
  return visited

def main (args : List String) : IO Unit := do
  let m :: ns := args | throw (IO.userError "expected module and declaration names")
  let names := ns.toArray.map String.toName
  if names.isEmpty then throw (IO.userError "missing targets")
  initSearchPath (← findSysroot)
  let e ← Lean.importModules #[{module := m.toName}] {}
  let cs ← closure e.constants.map₁ names
  IO.println s!"Fresh kernel replay of {cs.size} declarations"
  (← IO.getStdout).flush
  let k ← (← mkEmptyEnvironment).toKernelEnv.replay cs
  for n in names do
    let some (.thmInfo t) := k.find? n | throw (IO.userError s!"missing theorem {n}")
    let some (.thmInfo u) := cs[n]? | throw (IO.userError s!"missing input theorem {n}")
    unless t.type == u.type && t.value == u.value && t.levelParams == u.levelParams do
      throw (IO.userError s!"replay mismatch {n}")
    IO.println s!"PASS {n} equal statement, proof and universe parameters"
