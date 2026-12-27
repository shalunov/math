import Lean.CoreM
import Lean.Replay

/- Standalone audit driver. No new module is imported into the base environment.
   Stock modules and the authenticated symbolic providers are imported with trust level zero. -/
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
  let targets := [`ToralAbC.Symbolic.Spacer.size_bounds,
    `ToralAbC.Symbolic.Spacer.attained,
    `ToralAbC.Symbolic.Spacer.le_best,
    `ToralAbC.Symbolic.Spacer.mem_kept,
    `ToralAbC.Symbolic.Spacer.side_loss,
    `ToralAbC.Symbolic.Spacer.lift_side,
    `ToralAbC.Symbolic.Spacer.restrict_pairs,
    `ToralAbC.Symbolic.Spacer.best_loss,
    `ToralAbC.Symbolic.Spacer.both_empty,
    `ToralAbC.Symbolic.Spacer.one_empty,
    `ToralAbC.Symbolic.Spacer.fbar_eq,
    `ToralAbC.Symbolic.Spacer.fbar_nonneg,
    `ToralAbC.Symbolic.Spacer.deletion_bound,
    `ToralAbC.Symbolic.Spacer.exact_deletions,
    `ToralAbC.Symbolic.Spacer.deletion_ratio,
    `ToralAbC.Symbolic.Spacer.crop_length,
    `ToralAbC.Symbolic.Spacer.crop_exact,
    `ToralAbC.Symbolic.Spacer.crop_append,
    `ToralAbC.Symbolic.Spacer.Frame.split,
    `ToralAbC.Symbolic.Spacer.Frame.retained,
    `ToralAbC.Symbolic.Spacer.Frame.removed,
    `ToralAbC.Symbolic.Spacer.Frame.removed_le,
    `ToralAbC.Symbolic.Spacer.Frame.index_val,
    `ToralAbC.Symbolic.Spacer.Frame.in_body,
    `ToralAbC.Symbolic.Spacer.Frame.embed_get,
    `ToralAbC.Symbolic.Spacer.read_framed,
    `ToralAbC.Symbolic.Spacer.fresh_count,
    `ToralAbC.Symbolic.Spacer.block_size,
    `ToralAbC.Symbolic.Spacer.blockCore_eq,
    `ToralAbC.Symbolic.Spacer.physical_positions,
    `ToralAbC.Symbolic.Spacer.block_delete,
    `ToralAbC.Symbolic.Spacer.long_core,
    `ToralAbC.Symbolic.Spacer.block_restriction,
    `ToralAbC.Symbolic.Spacer.long_block_loss,
    `ToralAbC.Symbolic.Spacer.Frames.read_cons,
    `ToralAbC.Symbolic.Spacer.Frames.retained,
    `ToralAbC.Symbolic.Spacer.Frames.margin_loss,
    `ToralAbC.Symbolic.Spacer.Frames.hits_zero,
    `ToralAbC.Symbolic.Spacer.Frames.hits_mul,
    `ToralAbC.Symbolic.Spacer.Frames.hits_bound,
    `ToralAbC.Symbolic.Spacer.Frames.loss_bound,
    `ToralAbC.Symbolic.Spacer.Frames.read_cat,
    `ToralAbC.Symbolic.Spacer.Frames.read_ofFn,
    `ToralAbC.Symbolic.Spacer.Frames.all_cat,
    `ToralAbC.Symbolic.Spacer.read_sequence,
    `ToralAbC.Symbolic.Spacer.sequence_sizes,
    `ToralAbC.Symbolic.Spacer.twist_delete,
    `ToralAbC.Symbolic.Spacer.twist_loss,
    `ToralAbC.Symbolic.Spacer.allowance_mul,
    `ToralAbC.Symbolic.Spacer.penalty_bound,
    `ToralAbC.Symbolic.Spacer.input_lengths,
    `ToralAbC.Symbolic.Spacer.stage_twist,
    `ToralAbC.Symbolic.Spacer.name_loss,
    `ToralAbC.Symbolic.Spacer.name_loss_real]
  IO.println s!"stock roots {stock.map (·.module)}"
  unless stock.all (fun i => i.module == `IUDecoration || i.module == `IUInduction || i.module == `Init) do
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
