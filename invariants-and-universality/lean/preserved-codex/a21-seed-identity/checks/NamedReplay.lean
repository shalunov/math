import Lean.CoreM
import Lean.Replay

/- Standalone audit driver. No new module is imported into the base environment.
   Stock modules and the authenticated frozen FAAnchor provider are imported with trust level zero. -/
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
  let targets := [`ToralAbC.Symbolic.DepthOne.list_decode_zero,
    `ToralAbC.Symbolic.DepthOne.node_zero,
    `ToralAbC.Symbolic.DepthOne.seen_empty,
    `ToralAbC.Symbolic.DepthOne.support_empty,
    `ToralAbC.Symbolic.DepthOne.vector_zero,
    `ToralAbC.Symbolic.DepthOne.group_zero,
    `ToralAbC.Symbolic.DepthOne.translation_zero,
    `ToralAbC.Symbolic.DepthOne.observed_bot,
    `ToralAbC.Symbolic.DepthOne.origin_eq_iff,
    `ToralAbC.Symbolic.DepthOne.shift_signs,
    `ToralAbC.Symbolic.DepthOne.decoded_injective,
    `ToralAbC.Symbolic.DepthOne.seed_eq_iff,
    `ToralAbC.Symbolic.DepthOne.apart_of_pair_ne,
    `ToralAbC.Symbolic.DepthOne.pair_ne_of_label_ne,
    `ToralAbC.Symbolic.DepthOne.oldApart_any_label]
  IO.println s!"stock roots {stock.map (·.module)}"
  unless stock.all (fun i => i.module == `FAAnchor || i.module == `Init) do
    throw (IO.userError "unexpected dependency")
  let env ← importModules stock {} 0
  let base := env.toKernelEnv
  for target in targets do
    if (base.find? target).isSome then throw (IO.userError s!"target already in base: {target}")
  IO.println s!"replaying {fresh.size} distinct declarations, no added axioms or sorryAx uses"
  let replayed ← base.replay fresh
  for target in targets do
    let some (.thmInfo thm) := fresh[target]? | throw (IO.userError s!"absent: {target}")
    let some (.thmInfo result) := replayed.find? target | throw (IO.userError "target not replayed")
    unless thm.type == result.type && thm.value == result.value do
      throw (IO.userError "replayed theorem differs")
    IO.println s!"PASS Lean.Kernel.Environment.replay {target} type and proof match"
