import Lean.CoreM
import Lean.Replay

/- Standalone audit driver. No new module is imported into the base environment.
   Stock modules and the authenticated smooth and finite providers are imported with trust level zero. -/
open Lean

def main (mods : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := mods.map String.toName
  let mut stock : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for mod in names do
    let parts ← readModuleDataParts #[← findOLean mod]
    let some (md, _) := parts[0]? | throw (IO.userError "missing module data")
    for imp in md.imports do
      unless names.contains imp.module || stock.any (fun i => i.module == imp.module) do
        stock := stock.push imp
    IO.println s!"input {mod}, {md.constants.size} declarations"
    for ci in md.constants do
      if let .axiomInfo _ := ci then throw (IO.userError s!"new axiom {ci.name}")
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw (IO.userError s!"sorryAx in {ci.name}")
      if let some prev := fresh[ci.name]? then
        if prev != ci then throw (IO.userError s!"conflicting declarations {ci.name}")
      fresh := fresh.insert ci.name ci
  let target := `ToralAbC.Nested.nested_two_step
  let some (.thmInfo thm) := fresh[target]? | throw (IO.userError "target absent")
  IO.println s!"stock roots {stock.map (·.module)}"
  unless stock.all (fun i => i.module == `IUOverlap || i.module == `IUBranch || i.module == `Init) do
    throw (IO.userError "unexpected dependency")
  let env ← importModules stock {} 0
  let base := env.toKernelEnv
  if (base.find? target).isSome then throw (IO.userError "target in base")
  IO.println s!"replaying {fresh.size} distinct declarations, no added axioms or sorryAx uses"
  let replayed ← base.replay fresh
  let some (.thmInfo result) := replayed.find? target | throw (IO.userError "target not replayed")
  unless thm.type == result.type && thm.value == result.value do
    throw (IO.userError "replayed theorem differs")
  IO.println s!"PASS Lean.Kernel.Environment.replay {target} type and proof match"
