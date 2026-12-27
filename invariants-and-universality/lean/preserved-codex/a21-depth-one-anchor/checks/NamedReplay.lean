import Lean.CoreM
import Lean.Replay

/- Standalone audit driver. No new module is imported into the base environment.
   Stock modules and the authenticated frozen BRNames and NTNMatch providers are imported with trust level zero. -/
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
  let targets := [`ToralAbC.Symbolic.DepthOne.floor_bounds,
    `ToralAbC.Symbolic.DepthOne.floor_cover,
    `ToralAbC.Symbolic.DepthOne.Track.local_val,
    `ToralAbC.Symbolic.DepthOne.Track.bin_mono,
    `ToralAbC.Symbolic.DepthOne.Track.unbin,
    `ToralAbC.Symbolic.DepthOne.Track.bin_capacity,
    `ToralAbC.Symbolic.DepthOne.extend_at,
    `ToralAbC.Symbolic.DepthOne.finite_rate,
    `ToralAbC.Symbolic.DepthOne.Track.stripe,
    `ToralAbC.Symbolic.DepthOne.Track.span_dif,
    `ToralAbC.Symbolic.DepthOne.orient_lt,
    `ToralAbC.Symbolic.DepthOne.reflect_floor,
    `ToralAbC.Symbolic.DepthOne.order_floor,
    `ToralAbC.Symbolic.DepthOne.Track.turned_lt,
    `ToralAbC.Symbolic.DepthOne.cell_rate,
    `ToralAbC.Symbolic.DepthOne.coarse_rate,
    `ToralAbC.Symbolic.DepthOne.column_count,
    `ToralAbC.Symbolic.DepthOne.slot_count,
    `ToralAbC.Symbolic.DepthOne.side_count,
    `ToralAbC.Symbolic.DepthOne.q_one,
    `ToralAbC.Symbolic.DepthOne.ell_large,
    `ToralAbC.Symbolic.DepthOne.transport,
    `ToralAbC.Symbolic.DepthOne.old_eq,
    `ToralAbC.Symbolic.DepthOne.pair_raw,
    `ToralAbC.Symbolic.DepthOne.one_color,
    `ToralAbC.Symbolic.DepthOne.colored_rate,
    `ToralAbC.Symbolic.DepthOne.paired_cat,
    `ToralAbC.Symbolic.DepthOne.one_cat,
    `ToralAbC.Symbolic.DepthOne.chunk_length,
    `ToralAbC.Symbolic.DepthOne.chunk_at,
    `ToralAbC.Symbolic.DepthOne.first_block,
    `ToralAbC.Symbolic.DepthOne.cat0,
    `ToralAbC.Symbolic.DepthOne.literal,
    `ToralAbC.Symbolic.DepthOne.Track.fresh_cap,
    `ToralAbC.Symbolic.DepthOne.Track.keep_iff,
    `ToralAbC.Symbolic.DepthOne.Track.fresh_loss,
    `ToralAbC.Symbolic.DepthOne.Track.combined,
    `ToralAbC.Symbolic.DepthOne.normalize,
    `ToralAbC.Symbolic.DepthOne.guards,
    `ToralAbC.Symbolic.DepthOne.numeric,
    `ToralAbC.Symbolic.DepthOne.crop_at,
    `ToralAbC.Symbolic.DepthOne.absolute_get,
    `ToralAbC.Symbolic.DepthOne.ell_pos,
    `ToralAbC.Symbolic.DepthOne.scale_pos,
    `ToralAbC.Symbolic.DepthOne.width_eq,
    `ToralAbC.Symbolic.DepthOne.read_pair,
    `ToralAbC.Symbolic.DepthOne.match_bound,
    `ToralAbC.Symbolic.DepthOne.actual_length,
    `ToralAbC.Symbolic.DepthOne.period_ge,
    `ToralAbC.Symbolic.DepthOne.crop_bound,
    `ToralAbC.Symbolic.DepthOne.realized_pair,
    `ToralAbC.Symbolic.DepthOne.apart]
  IO.println s!"stock roots {stock.map (·.module)}"
  unless stock.all (fun i => i.module == `BRNames || i.module == `NTNMatch || i.module == `Init) do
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
