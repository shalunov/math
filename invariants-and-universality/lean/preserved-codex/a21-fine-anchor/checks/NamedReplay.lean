import Lean.CoreM
import Lean.Replay

/- Standalone audit driver. No new module is imported into the base environment.
   Stock modules and the authenticated frozen DAAnchor provider are imported with trust level zero. -/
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
      for old in [`ToralAbC.Symbolic.DepthOne.apart, `ToralAbC.Symbolic.DepthOne.match_bound, `ToralAbC.Symbolic.DepthOne.crop_bound, `ToralAbC.Symbolic.DepthOne.read_pair, `ToralAbC.Symbolic.DepthOne.pair_raw, `ToralAbC.Symbolic.DepthOne.colored_rate, `ToralAbC.Symbolic.DepthOne.coarse_rate] do
        if ci.getUsedConstantsAsSet.contains old then
          throw (IO.userError s!"unexpected common-cube dependence in {ci.name} on {old}")
      if let some prev := fresh[ci.name]? then
        if prev != ci then throw (IO.userError s!"conflicting declarations {ci.name}")
      fresh := fresh.insert ci.name ci
  let targets := [`ToralAbC.Symbolic.DepthOne.Fine.repeat_step,
    `ToralAbC.Symbolic.DepthOne.Fine.step,
    `ToralAbC.Symbolic.DepthOne.Fine.run_cost,
    `ToralAbC.Symbolic.DepthOne.Fine.potential,
    `ToralAbC.Symbolic.DepthOne.Fine.fast,
    `ToralAbC.Symbolic.DepthOne.Fine.fast_rate,
    `ToralAbC.Symbolic.DepthOne.Fine.encoded_rate,
    `ToralAbC.Symbolic.DepthOne.Fine.actual_L,
    `ToralAbC.Symbolic.DepthOne.Fine.full_size,
    `ToralAbC.Symbolic.DepthOne.Fine.length_formula,
    `ToralAbC.Symbolic.DepthOne.Fine.read_cells,
    `ToralAbC.Symbolic.DepthOne.Fine.read_at,
    `ToralAbC.Symbolic.DepthOne.Fine.surviving,
    `ToralAbC.Symbolic.DepthOne.Fine.span_gap,
    `ToralAbC.Symbolic.DepthOne.Fine.cell_weight,
    `ToralAbC.Symbolic.DepthOne.Fine.double_floor,
    `ToralAbC.Symbolic.DepthOne.Fine.subgrid,
    `ToralAbC.Symbolic.DepthOne.Fine.exposure,
    `ToralAbC.Symbolic.DepthOne.Fine.stream_bound,
    `ToralAbC.Symbolic.DepthOne.Fine.clear_cost,
    `ToralAbC.Symbolic.DepthOne.Fine.color_bound,
    `ToralAbC.Symbolic.DepthOne.Fine.body_bound,
    `ToralAbC.Symbolic.DepthOne.Fine.large_crops,
    `ToralAbC.Symbolic.DepthOne.Fine.quarter,
    `ToralAbC.Symbolic.DepthOne.Fine.half_distance,
    `ToralAbC.Symbolic.DepthOne.Fine.count_min,
    `ToralAbC.Symbolic.DepthOne.Fine.fine_positive,
    `ToralAbC.Symbolic.DepthOne.Fine.long_enough,
    `ToralAbC.Symbolic.DepthOne.Fine.physical_bound,
    `ToralAbC.Symbolic.DepthOne.Fine.match_quarter,
    `ToralAbC.Symbolic.DepthOne.apart_of_seed_ne,
    `ToralAbC.Symbolic.DepthOne.oldApart_seed]
  IO.println s!"stock roots {stock.map (·.module)}"
  unless stock.all (fun i => i.module == `DAAnchor || i.module == `Init) do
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
