import Lean.CoreM
import Lean.Replay

/- Standalone audit driver. No new module is imported into the base environment.
   Stock modules and the authenticated frozen GRRoster provider are imported with trust level zero. -/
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
  let targets := [`ToralAbC.Nested.Scheduled.Stage.even,
    `ToralAbC.Nested.Scheduled.Stage.wide,
    `ToralAbC.Nested.Scheduled.Stage.blocks_pos,
    `ToralAbC.Nested.Scheduled.Stage.groups_pos,
    `ToralAbC.Nested.Scheduled.Stage.unit_pos,
    `ToralAbC.Nested.Scheduled.Stage.mult,
    `ToralAbC.Nested.Scheduled.Stage.columns,
    `ToralAbC.Nested.Scheduled.Stage.grid_dvd,
    `ToralAbC.Nested.Scheduled.Stage.multiplicity,
    `ToralAbC.Nested.Scheduled.size_ge,
    `ToralAbC.Nested.Scheduled.Stage.row_counts,
    `ToralAbC.Nested.Scheduled.Stage.actual_rows,
    `ToralAbC.Nested.Scheduled.Stage.actual_old,
    `ToralAbC.Nested.Scheduled.Stage.actual_new,
    `ToralAbC.Nested.Scheduled.Stage.decode_place,
    `ToralAbC.Nested.Scheduled.Stage.exhaust,
    `ToralAbC.Nested.Scheduled.Stage.flat_index,
    `ToralAbC.Nested.Scheduled.Stage.group_width,
    `ToralAbC.Nested.Scheduled.Stage.margin_width,
    `ToralAbC.Nested.Scheduled.Stage.residue,
    `ToralAbC.Nested.Scheduled.Stage.block_index,
    `ToralAbC.Nested.Scheduled.Stage.cuts,
    `ToralAbC.Nested.Scheduled.Stage.central_at,
    `ToralAbC.Nested.Scheduled.Stage.gap,
    `ToralAbC.Nested.Scheduled.Stage.central_block,
    `ToralAbC.Nested.Scheduled.Stage.first_out,
    `ToralAbC.Nested.Scheduled.Stage.final_out,
    `ToralAbC.Nested.Scheduled.Stage.slots_present,
    `ToralAbC.Nested.Scheduled.Stage.inherited,
    `ToralAbC.Nested.Scheduled.Stage.central_visible,
    `ToralAbC.Nested.Scheduled.Stage.margin_visible,
    `ToralAbC.Nested.Scheduled.Stage.stay_visible,
    `ToralAbC.Nested.Scheduled.Stage.translate_digit,
    `ToralAbC.Nested.Scheduled.Stage.cancel_digit,
    `ToralAbC.Nested.Scheduled.Stage.recover,
    `ToralAbC.Nested.Scheduled.Stage.pair_flat,
    `ToralAbC.Nested.Scheduled.Stage.chunk_flat,
    `ToralAbC.Nested.Scheduled.Stage.group_flat,
    `ToralAbC.Nested.Scheduled.Stage.address_flat,
    `ToralAbC.Nested.Scheduled.Stage.balanced,
    `ToralAbC.Nested.Scheduled.Stage.read_place,
    `ToralAbC.Nested.Scheduled.Stage.slot_count,
    `ToralAbC.Nested.Scheduled.Stage.exact_count,
    `ToralAbC.Nested.Scheduled.Stage.receiver,
    `ToralAbC.Nested.Scheduled.Stage.column_length,
    `ToralAbC.Nested.Scheduled.Stage.column_eq,
    `ToralAbC.Nested.Scheduled.Stage.instruction_list,
    `ToralAbC.Nested.Scheduled.Stage.read_digit,
    `ToralAbC.Nested.Scheduled.Stage.recover_at,
    `ToralAbC.Nested.Scheduled.Stage.visible_iff,
    `ToralAbC.Nested.Scheduled.Stage.coordinate_eq,
    `ToralAbC.Nested.Scheduled.Stage.projected_at,
    `ToralAbC.Nested.Scheduled.Stage.projected_digits,
    `ToralAbC.Nested.Scheduled.Stage.projected_prefix,
    `ToralAbC.Nested.Scheduled.Stage.inherited_product,
    `ToralAbC.Nested.Scheduled.Stage.inherited_digits,
    `ToralAbC.Nested.Scheduled.Stage.stay_product,
    `ToralAbC.Nested.Scheduled.Stage.center_list_eq,
    `ToralAbC.Nested.Scheduled.Stage.middle_digit,
    `ToralAbC.Nested.Scheduled.Stage.edge_digit,
    `ToralAbC.Nested.Scheduled.Stage.stay_digit,
    `ToralAbC.Nested.Scheduled.Stage.center_prefix,
    `ToralAbC.Nested.Scheduled.Stage.center_digits,
    `ToralAbC.Nested.Scheduled.Stage.margin_recovery,
    `ToralAbC.Nested.Scheduled.Stage.recover_row,
    `ToralAbC.Nested.Scheduled.Stage.column_injective,
    `ToralAbC.Nested.Scheduled.Stage.full_comparison,
    `ToralAbC.Nested.Scheduled.Stage.stay_center,
    `ToralAbC.Nested.Scheduled.Stage.inherited_rows,
    `ToralAbC.Nested.Scheduled.Stage.center_rows,
    `ToralAbC.Nested.Scheduled.Stage.birth_rows,
    `ToralAbC.Nested.Scheduled.Stage.inherited_fibers,
    `ToralAbC.Nested.Scheduled.Stage.center_fibers,
    `ToralAbC.Nested.Scheduled.Stage.c_grid,
    `ToralAbC.Nested.Scheduled.Stage.stripe_order,
    `ToralAbC.Nested.Scheduled.Stage.inherited_digit,
    `ToralAbC.Nested.Scheduled.Stage.within_center,
    `ToralAbC.Nested.Scheduled.Stage.birth_columns,
    `ToralAbC.Nested.Scheduled.Stage.stay_columns,
    `ToralAbC.Nested.Scheduled.Stage.aligned_words,
    `ToralAbC.Nested.Scheduled.Stage.scheduled_words]
  IO.println s!"stock roots {stock.map (·.module)}"
  unless stock.all (fun i => i.module == `GRRoster || i.module == `Init) do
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
