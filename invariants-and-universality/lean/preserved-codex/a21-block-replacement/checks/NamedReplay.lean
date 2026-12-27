import Lean.CoreM
import Lean.Replay

/- Standalone audit driver. No new module is imported into the base environment.
   Stock modules and the authenticated frozen FSNames provider are imported with trust level zero. -/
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
  let targets := [`ToralAbC.Symbolic.Replacement.Grid.mem_group,
    `ToralAbC.Symbolic.Replacement.Grid.occupied,
    `ToralAbC.Symbolic.Replacement.Grid.mass,
    `ToralAbC.Symbolic.Replacement.Grid.chain,
    `ToralAbC.Symbolic.Replacement.Grid.comparable,
    `ToralAbC.Symbolic.Replacement.Grid.count,
    `ToralAbC.Symbolic.Replacement.Grid.first_mem,
    `ToralAbC.Symbolic.Replacement.Grid.last_mem,
    `ToralAbC.Symbolic.Replacement.Grid.bounds,
    `ToralAbC.Symbolic.Replacement.Grid.ordered,
    `ToralAbC.Symbolic.Replacement.Bank.cons,
    `ToralAbC.Symbolic.Replacement.Bank.append,
    `ToralAbC.Symbolic.Replacement.Bank.length,
    `ToralAbC.Symbolic.Replacement.Bank.drop,
    `ToralAbC.Symbolic.Replacement.Bank.take,
    `ToralAbC.Symbolic.Replacement.Bank.one,
    `ToralAbC.Symbolic.Replacement.Bank.index_mono,
    `ToralAbC.Symbolic.Replacement.Bank.interval,
    `ToralAbC.Symbolic.Replacement.Bank.capacity,
    `ToralAbC.Symbolic.Replacement.unbalanced,
    `ToralAbC.Symbolic.Replacement.short_cases,
    `ToralAbC.Symbolic.Replacement.long_deficit,
    `ToralAbC.Symbolic.Replacement.cell_charge,
    `ToralAbC.Symbolic.Replacement.Grid.one_side,
    `ToralAbC.Symbolic.Replacement.Grid.coloring,
    `ToralAbC.Symbolic.Replacement.Grid.color_match,
    `ToralAbC.Symbolic.Replacement.Grid.color_bound,
    `ToralAbC.Symbolic.Replacement.Grid.inside,
    `ToralAbC.Symbolic.Replacement.Grid.span_ends,
    `ToralAbC.Symbolic.Replacement.Grid.span_fit,
    `ToralAbC.Symbolic.Replacement.Grid.span_positive,
    `ToralAbC.Symbolic.Replacement.Grid.span_sum,
    `ToralAbC.Symbolic.Replacement.Grid.slice_len,
    `ToralAbC.Symbolic.Replacement.Grid.enum_mem,
    `ToralAbC.Symbolic.Replacement.Grid.slice_get,
    `ToralAbC.Symbolic.Replacement.Grid.slice_old,
    `ToralAbC.Symbolic.Replacement.total_charge,
    `ToralAbC.Symbolic.Replacement.normalize_charge,
    `ToralAbC.Symbolic.Replacement.Grid.filtered_mass,
    `ToralAbC.Symbolic.Replacement.Grid.labelled,
    `ToralAbC.Symbolic.Replacement.equal_mass,
    `ToralAbC.Symbolic.Replacement.old_spans,
    `ToralAbC.Symbolic.Replacement.visited_charge,
    `ToralAbC.Symbolic.Replacement.match_charge,
    `ToralAbC.Symbolic.Replacement.replace_blocks,
    `ToralAbC.Symbolic.Replacement.cursor_zero,
    `ToralAbC.Symbolic.Replacement.core_zero,
    `ToralAbC.Symbolic.Replacement.body_split,
    `ToralAbC.Symbolic.Replacement.core_interval,
    `ToralAbC.Symbolic.Replacement.cursor_fit,
    `ToralAbC.Symbolic.Replacement.alignment,
    `ToralAbC.Symbolic.Replacement.full_bounds,
    `ToralAbC.Symbolic.Replacement.trim_sub,
    `ToralAbC.Symbolic.Replacement.trim_iff,
    `ToralAbC.Symbolic.Replacement.run_trim,
    `ToralAbC.Symbolic.Replacement.trim_cost,
    `ToralAbC.Symbolic.Replacement.flat_cat,
    `ToralAbC.Symbolic.Replacement.run_cat,
    `ToralAbC.Symbolic.Replacement.bodies_cat,
    `ToralAbC.Symbolic.Replacement.bodies_ofFn,
    `ToralAbC.Symbolic.Replacement.Input.copies,
    `ToralAbC.Symbolic.Replacement.Input.physical,
    `ToralAbC.Symbolic.Replacement.Input.core_eq,
    `ToralAbC.Symbolic.Replacement.Input.middle_eq,
    `ToralAbC.Symbolic.Replacement.Input.middle_cost,
    `ToralAbC.Symbolic.Replacement.Input.full_present,
    `ToralAbC.Symbolic.Replacement.Input.survives,
    `ToralAbC.Symbolic.Replacement.Input.substantial,
    `ToralAbC.Symbolic.Replacement.Input.middle_replace,
    `ToralAbC.Symbolic.Replacement.Input.core_replace,
    `ToralAbC.Symbolic.Replacement.Input.twist_replace,
    `ToralAbC.Symbolic.Replacement.actual_packet,
    `ToralAbC.Symbolic.Replacement.actual_size,
    `ToralAbC.Symbolic.Replacement.actual_middle,
    `ToralAbC.Symbolic.Replacement.projected_positive,
    `ToralAbC.Symbolic.Replacement.via_cores,
    `ToralAbC.Symbolic.Replacement.name_replacement]
  IO.println s!"stock roots {stock.map (·.module)}"
  unless stock.all (fun i => i.module == `FSNames || i.module == `Init) do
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
