import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Environment

open Lean

def endpoint : Name :=
  `InvariantsUniversality.SmoothFiber9416.printed_countable_base_smooth_fiber_counterexample_original_raw

/-- Reachability in declaration types and values, including mutual inductive families. -/
def dependencies (all : Std.HashMap Name ConstantInfo) (target : Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := #[target]
  let mut seen : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some ci := all[n]? | throw <| IO.userError s!"Missing constant {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe or partial constant {n}"
    seen := seen.insert n ci
    match ci with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      IO.println s!"Axiom {n}"
    | .inductInfo v => todo := todo ++ v.all.toArray
    | .quotInfo _ => todo := todo.push `Eq
    | _ => pure ()
    for k in ci.getUsedConstantsAsSet do
      if !seen.contains k then todo := todo.push k
  return seen

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← Lean.importModules #[{module := `Printed}] {}
  let cs ← dependencies env.constants.map₁ endpoint
  IO.println s!"Replaying {cs.size} declarations for {endpoint}"
  (← IO.getStdout).flush
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay cs
  let some (.thmInfo t) := fresh.find? endpoint | throw <| IO.userError "Missing theorem"
  let some (.thmInfo u) := cs[endpoint]? | throw <| IO.userError "Missing input theorem"
  unless t.type == u.type && t.value == u.value && t.levelParams == u.levelParams do
    throw <| IO.userError "Theorem differs"
  IO.println "PASS theorem type and proof after replay in an empty kernel environment"
