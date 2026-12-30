import Lean.Replay
import Lean.CoreM

/-! Standalone receipt tool. Reuse the untouched providers and replay
the full positive_borel proof over stock imports only. -/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := (← IO.FS.lines "Audit.lean").filterMap fun s =>
    if s.startsWith "#print axioms " then some ((s.drop 14).toString.toName) else none
  if roots.isEmpty then throw <| IO.userError "empty declaration list"
  let modules ← IO.FS.lines "terminals"
  let bases ← IO.FS.lines "bases"
  let pre ← importModules (bases.map fun m => {module := m.toName}) {}
  let env ← importModules (modules.map fun m => {module := m.toName}) {}
  let mut todo := roots.toList
  let mut closure : Std.HashMap Name ConstantInfo := {}
  for n in roots do
    if pre.contains n then throw <| IO.userError s!"root already imported {n}"
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if closure.contains n || pre.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial dependency {n}"
    closure := closure.insert n ci
    for m in ci.getUsedConstantsAsSet do
      if !closure.contains m then todo := m :: todo
    match ci with
    | .inductInfo v => todo := v.all ++ todo
    | .ctorInfo v => todo := v.induct :: todo
    | .axiomInfo _ => throw <| IO.userError s!"new axiom {n}"
    | _ => pure ()
  let mut seen : Std.HashSet Name := {}
  let out ← IO.FS.Handle.mk "root-declarations.tsv" .write
  for (n, _) in closure do
    let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"missing module {n}"
    let mid := env.header.moduleNames[i.toNat]!
    seen := seen.insert mid
    out.putStrLn s!"{mid}\t{n}"
  out.flush
  IO.println s!"Reached {seen.size} non-stock modules from {roots.size} roots"
  IO.println s!"Replaying {closure.size} fresh declarations for {roots.size} roots over {bases.size} unchanged direct imports"
  (← IO.getStdout).flush
  let fresh ← pre.toKernelEnv.replay closure
  for n in roots do
    let some k := fresh.find? n | throw <| IO.userError s!"missing result {n}"
    if k.type != (closure.get! n).type then throw <| IO.userError s!"type mismatch {n}"
    IO.println s!"PASS {n}"
  IO.println s!"PASS fresh kernel replay of all {roots.size} named closures over original verified providers"
