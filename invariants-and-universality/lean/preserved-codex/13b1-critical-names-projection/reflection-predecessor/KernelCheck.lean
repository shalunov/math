import Lean.Replay
import Lean.CoreM

/-! Tool only. Read names listed by Audit.lean, take their transitive closure
in Lean's private environment and send it to the stock kernel from empty.
The tool is never imported by a proof file. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := (← IO.FS.lines "Audit.lean").filterMap fun s =>
    if s.startsWith "#print axioms " then some ((s.drop 14).toString.toName) else none
  if roots.isEmpty then throw <| IO.userError "empty root list"
  let mods ← IO.FS.lines "terminals"
  let env ← importModules (mods.map fun m => {module := m.toName}) {}
  let mut todo := roots.toList
  let mut closure : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if closure.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial dependency {n}"
    closure := closure.insert n ci
    for m in ci.getUsedConstantsAsSet do
      if !closure.contains m then todo := m :: todo
    match ci with
    | .inductInfo v => todo := v.all ++ todo
    | .ctorInfo v => todo := v.induct :: todo
    | .quotInfo _ => todo := `Eq :: todo
    | .axiomInfo _ =>
      IO.println s!"AXIOM {n}"
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"unapproved axiom {n}"
    | _ => pure ()
  IO.println s!"Replaying {closure.size} declarations for {roots.size} roots"
  (← IO.getStdout).flush
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay closure
  for n in roots do
    let some k := fresh.find? n | throw <| IO.userError s!"missing result {n}"
    if k.type != (closure.get! n).type then throw <| IO.userError s!"type mismatch {n}"
    IO.println s!"PASS {n}"
  IO.println s!"PASS empty kernel replay of all {roots.size} named closures"
