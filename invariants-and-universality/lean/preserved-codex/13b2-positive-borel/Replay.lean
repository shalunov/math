import Lean.Replay
import Lean.CoreM
open Lean
set_option autoImplicit false
set_option warningAsError true

def main (args : List String) : IO Unit := do
  let [entry, path, out] := args | throw <| IO.userError "expected module, names and dependency output"
  initSearchPath (← findSysroot)
  let roots := (← IO.FS.lines path).map (·.toName)
  if roots.isEmpty then throw <| IO.userError "no names"
  let env ← importModules #[{ module := entry.toName }] {} (trustLevel := 0)
  let mut work := roots.toList
  let mut taken : Std.HashMap Name ConstantInfo := {}
  let h ← IO.FS.Handle.mk out .write
  while !work.isEmpty do
    let n := work.head!
    work := work.tail!
    if taken.contains n then continue
    let some v := env.find? n | throw <| IO.userError s!"no declaration {n}"
    if v.isUnsafe || v.isPartial then throw <| IO.userError s!"unsafe or partial {n}"
    taken := taken.insert n v
    let some mod := env.getModuleIdxFor? n | throw <| IO.userError s!"no owner for {n}"
    h.putStrLn s!"{env.header.moduleNames[mod.toNat]!}\t{n}"
    for m in v.getUsedConstantsAsSet do
      if !taken.contains m then work := m :: work
    match v with
    | .inductInfo i => work := i.all ++ work
    | .ctorInfo c => work := c.induct :: work
    | .quotInfo _ => work := `Eq :: work
    | .axiomInfo _ =>
      unless [`Classical.choice, `propext, `Quot.sound].contains n do
        throw <| IO.userError s!"unexpected axiom {n}"
      IO.println s!"axiom {n}"
    | _ => pure ()
  h.flush
  IO.println s!"replaying {taken.size} declarations from {roots.size} roots, entry {entry}"
  (← IO.getStdout).flush
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay taken
  for n in roots do
    let some v := fresh.find? n | throw <| IO.userError s!"absent {n}"
    unless v.type == (taken.get! n).type do throw <| IO.userError s!"different type {n}"
    IO.println s!"verified {n}"
  IO.println s!"PASS {roots.size} roots"

