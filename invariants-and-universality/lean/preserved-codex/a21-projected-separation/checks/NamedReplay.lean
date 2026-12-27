import Lean.CoreM
import Lean.Replay

/- Standalone audit driver. No new module is imported into the base environment.
   Stock modules and the authenticated frozen SILabels provider are imported with trust level zero. -/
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
  let targets := [`ToralAbC.Symbolic.DepthTwo.node_one,
    `ToralAbC.Symbolic.DepthTwo.seen_only,
    `ToralAbC.Symbolic.DepthTwo.high_zero,
    `ToralAbC.Symbolic.DepthTwo.unit_vector,
    `ToralAbC.Symbolic.DepthTwo.observed_range,
    `ToralAbC.Symbolic.DepthTwo.odd_difference,
    `ToralAbC.Symbolic.DepthTwo.opposite,
    `ToralAbC.Symbolic.DepthTwo.slot_eq,
    `ToralAbC.Symbolic.DepthTwo.fine_eq,
    `ToralAbC.Symbolic.DepthTwo.columns_eq,
    `ToralAbC.Symbolic.DepthTwo.min_slabs,
    `ToralAbC.Symbolic.DepthTwo.ell_min,
    `ToralAbC.Symbolic.DepthTwo.reps_pos,
    `ToralAbC.Symbolic.DepthTwo.fine_pos,
    `ToralAbC.Symbolic.DepthTwo.turn_eq,
    `ToralAbC.Symbolic.DepthTwo.turn_min,
    `ToralAbC.Symbolic.DepthTwo.turn_big,
    `ToralAbC.Symbolic.DepthTwo.product_list,
    `ToralAbC.Symbolic.DepthTwo.unpack,
    `ToralAbC.Symbolic.DepthTwo.roster_map,
    `ToralAbC.Symbolic.DepthTwo.crop_get,
    `ToralAbC.Symbolic.DepthTwo.preword_get,
    `ToralAbC.Symbolic.DepthTwo.allowance_floor,
    `ToralAbC.Symbolic.DepthTwo.kept_length,
    `ToralAbC.Symbolic.DepthTwo.kept_sum,
    `ToralAbC.Symbolic.DepthTwo.turn_denom,
    `ToralAbC.Symbolic.DepthTwo.kept_turn,
    `ToralAbC.Symbolic.DepthTwo.kept_pos,
    `ToralAbC.Symbolic.DepthTwo.length_guards,
    `ToralAbC.Symbolic.DepthTwo.key_data,
    `ToralAbC.Symbolic.DepthTwo.distinguish,
    `ToralAbC.Symbolic.DepthTwo.signal_cells,
    `ToralAbC.Symbolic.DepthTwo.signal_at,
    `ToralAbC.Symbolic.DepthTwo.occurrence,
    `ToralAbC.Symbolic.DepthTwo.match_read,
    `ToralAbC.Symbolic.DepthTwo.inside_turn,
    `ToralAbC.Symbolic.DepthTwo.cyclic_cells,
    `ToralAbC.Symbolic.DepthTwo.cell_floor,
    `ToralAbC.Symbolic.DepthTwo.sum_local,
    `ToralAbC.Symbolic.DepthTwo.collision_unique,
    `ToralAbC.Symbolic.DepthTwo.unequal_cell,
    `ToralAbC.Symbolic.DepthTwo.unequal_stream,
    `ToralAbC.Symbolic.DepthTwo.unequal_mass,
    `ToralAbC.Symbolic.DepthTwo.turn_floor,
    `ToralAbC.Symbolic.DepthTwo.collision_mass,
    `ToralAbC.Symbolic.DepthTwo.total_mass,
    `ToralAbC.Symbolic.DepthTwo.one_sixth,
    `ToralAbC.Symbolic.DepthTwo.two_thirds,
    `ToralAbC.Symbolic.DepthTwo.projected_cost,
    `ToralAbC.Symbolic.DepthTwo.projected_match,
    `ToralAbC.Symbolic.DepthTwo.projected_separation]
  IO.println s!"stock roots {stock.map (·.module)}"
  unless stock.all (fun i => i.module == `SILabels || i.module == `Init) do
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
