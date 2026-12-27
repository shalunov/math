import Lean.CoreM
import Lean.Replay

/- Standalone audit driver. No new module is imported into the base environment.
   Stock modules and the authenticated frozen SWScheduled, IUDecoration and FSTwist providers are imported with trust level zero. -/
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
  let targets := [`ToralAbC.Nested.Variable.rank_mono,
    `ToralAbC.Nested.Variable.label_bound,
    `ToralAbC.Nested.Variable.rank_step,
    `ToralAbC.Nested.Variable.label_level,
    `ToralAbC.Nested.Variable.covers,
    `ToralAbC.Nested.Variable.active_level,
    `ToralAbC.Nested.Variable.room,
    `ToralAbC.Nested.Variable.capacity,
    `ToralAbC.Nested.Variable.slot_complete,
    `ToralAbC.Nested.Variable.unseen,
    `ToralAbC.Nested.Variable.slot_shift,
    `ToralAbC.Nested.Variable.rho_same,
    `ToralAbC.Nested.Variable.sample_free,
    `ToralAbC.Nested.Variable.act_zero,
    `ToralAbC.Nested.Variable.act_add,
    `ToralAbC.Nested.Variable.act_free,
    `ToralAbC.Nested.Variable.subordinate,
    `ToralAbC.Nested.Variable.include_old,
    `ToralAbC.Nested.Variable.project_group,
    `ToralAbC.Nested.Variable.Frame.output,
    `ToralAbC.Nested.Variable.Frame.read_at,
    `ToralAbC.Nested.Variable.Frame.read_code,
    `ToralAbC.Nested.Variable.Frame.exhaust,
    `ToralAbC.Nested.Variable.Frame.base_flat,
    `ToralAbC.Nested.Variable.Frame.slot_flat,
    `ToralAbC.Nested.Variable.Frame.block_flat,
    `ToralAbC.Nested.Variable.Frame.group_flat,
    `ToralAbC.Nested.Variable.Frame.raw_flat,
    `ToralAbC.Nested.Variable.Frame.reads,
    `ToralAbC.Nested.Variable.stripe_even,
    `ToralAbC.Nested.Variable.rotate_swap,
    `ToralAbC.Nested.Variable.Frame.joint_base,
    `ToralAbC.Nested.Variable.Frame.joint_flat,
    `ToralAbC.Nested.Variable.Frame.stripe_pair,
    `ToralAbC.Nested.Variable.Frame.cyclic_count,
    `ToralAbC.Nested.Variable.rev_swap,
    `ToralAbC.Nested.Variable.Frame.rev_base,
    `ToralAbC.Nested.Variable.Frame.rev_slot,
    `ToralAbC.Nested.Variable.Frame.rev_middle,
    `ToralAbC.Nested.Variable.Frame.rev_visible,
    `ToralAbC.Nested.Variable.Frame.rev_at,
    `ToralAbC.Nested.Variable.Frame.unmarked_rev,
    `ToralAbC.Nested.Variable.Frame.letter_flat,
    `ToralAbC.Nested.Variable.Frame.letter_at,
    `ToralAbC.Nested.Variable.Frame.inherited_read,
    `ToralAbC.Nested.Variable.Frame.exact_pairs,
    `ToralAbC.Nested.Variable.Frame.inherited_code,
    `ToralAbC.Nested.Variable.Frame.skew,
    `ToralAbC.Nested.Variable.Frame.slot_onto,
    `ToralAbC.Nested.Variable.Frame.detect,
    `ToralAbC.Nested.Variable.Frame.middle_iff,
    `ToralAbC.Nested.Variable.Frame.letter_eq,
    `ToralAbC.Nested.Variable.Frame.center,
    `ToralAbC.Nested.Variable.Frame.product,
    `ToralAbC.Nested.Variable.Frame.letter_inj,
    `ToralAbC.Nested.Variable.groups_large,
    `ToralAbC.Nested.Variable.config_injective,
    `ToralAbC.Nested.Variable.Config.used,
    `ToralAbC.Nested.Variable.height_next,
    `ToralAbC.Nested.Variable.height_eq,
    `ToralAbC.Nested.Variable.realized,
    `ToralAbC.Nested.Variable.k_eq,
    `ToralAbC.Nested.Variable.late,
    `ToralAbC.Nested.Variable.through_local,
    `ToralAbC.Nested.Variable.through.before,
    `ToralAbC.Nested.Variable.through.rank_eq,
    `ToralAbC.Nested.Variable.through.same,
    `ToralAbC.Nested.Variable.phase_step,
    `ToralAbC.Nested.Variable.through.phase_eq,
    `ToralAbC.Nested.Variable.local_stage,
    `ToralAbC.Nested.Variable.limit_continuous,
    `ToralAbC.Nested.Variable.smooth_realization,
    `ToralAbC.Nested.Variable.old_code,
    `ToralAbC.Nested.Variable.new_code,
    `ToralAbC.Nested.Variable.old_inj,
    `ToralAbC.Nested.Variable.physical_read,
    `ToralAbC.Nested.Variable.instruction_read,
    `ToralAbC.Nested.Variable.native_pairs,
    `ToralAbC.Nested.Variable.inc,
    `ToralAbC.Nested.Variable.expose_row,
    `ToralAbC.Nested.Variable.lower_row,
    `ToralAbC.Nested.Variable.lower_view,
    `ToralAbC.Nested.Variable.refine_count,
    `ToralAbC.Nested.Variable.adjacent,
    `ToralAbC.Nested.Variable.nclasses,
    `ToralAbC.Nested.Variable.q0,
    `ToralAbC.Nested.Variable.product_equivalence,
    `ToralAbC.Nested.Variable.central_equivalence,
    `ToralAbC.Nested.Variable.move_view,
    `ToralAbC.Nested.Variable.move_zero,
    `ToralAbC.Nested.Variable.move_add,
    `ToralAbC.Nested.Variable.free,
    `ToralAbC.Nested.Variable.predecessor,
    `ToralAbC.Nested.Variable.quotient_onto,
    `ToralAbC.Nested.Variable.skew_old,
    `ToralAbC.Nested.Variable.skew_closed,
    `ToralAbC.Nested.Variable.distinct_orbit,
    `ToralAbC.Nested.Variable.recurrence,
    `ToralAbC.Nested.Variable.two,
    `ToralAbC.Nested.Variable.decorated_length,
    `ToralAbC.Nested.Variable.name_length,
    `ToralAbC.Nested.Variable.join_injective,
    `ToralAbC.Nested.Variable.name_inj,
    `ToralAbC.Nested.Variable.κ_read,
    `ToralAbC.Nested.Variable.word_count,
    `ToralAbC.Nested.Variable.occurrence_length,
    `ToralAbC.Nested.Variable.reblocking,
    `ToralAbC.Nested.Variable.trace_length,
    `ToralAbC.Nested.Variable.trace_next,
    `ToralAbC.Nested.Variable.propagated,
    `ToralAbC.Nested.Variable.born_ge,
    `ToralAbC.Nested.Variable.born_iff,
    `ToralAbC.Nested.Variable.birth_step,
    `ToralAbC.Nested.Variable.birth_test,
    `ToralAbC.Nested.Variable.birth_product,
    `ToralAbC.Nested.Variable.language_fiber,
    `ToralAbC.Nested.Variable.Sparse.fixed,
    `ToralAbC.Nested.Variable.Sparse.append,
    `ToralAbC.Nested.Variable.Sparse.concatenate,
    `ToralAbC.Nested.Variable.Sparse.copies,
    `ToralAbC.Nested.Variable.Sparse.decorated,
    `ToralAbC.Nested.Variable.same_positions,
    `ToralAbC.Nested.Variable.fbar_upper,
    `ToralAbC.Nested.Variable.Sparse.total_changes,
    `ToralAbC.Nested.Variable.Sparse.small,
    `ToralAbC.Nested.Variable.dim_big,
    `ToralAbC.Nested.Variable.missed,
    `ToralAbC.Nested.Variable.Frame.sparse_slot,
    `ToralAbC.Nested.Variable.distinct_level,
    `ToralAbC.Nested.Variable.old_sparse,
    `ToralAbC.Nested.Variable.sparse_words,
    `ToralAbC.Nested.Variable.level_one,
    `ToralAbC.Nested.Variable.small_decoration,
    `ToralAbC.Nested.Variable.no_uniform_separation,
    `ToralAbC.Nested.Variable.collapse_iff,
    `ToralAbC.Nested.Variable.even_column_iff,
    `ToralAbC.Nested.Variable.outside_orbit,
    `ToralAbC.Nested.Variable.small_outside_orbit,
    `ToralAbC.Nested.Variable.body_length,
    `ToralAbC.Nested.Variable.read_twist,
    `ToralAbC.Nested.Variable.retained,
    `ToralAbC.Nested.Variable.crop_loss,
    `ToralAbC.Nested.Variable.eventual_level,
    `ToralAbC.Nested.Variable.eventual_rank,
    `ToralAbC.Nested.Variable.group_inj,
    `ToralAbC.Nested.Variable.group_bound,
    `ToralAbC.Nested.Variable.detect_move,
    `ToralAbC.Nested.Variable.read_compatible,
    `ToralAbC.Nested.Variable.odd_actions_iff,
    `ToralAbC.Nested.Variable.multiplicity,
    `ToralAbC.Nested.Variable.uniform_physical,
    `ToralAbC.Nested.Variable.uniform_language,
    `ToralAbC.Nested.Variable.variable_hierarchy]
  IO.println s!"stock roots {stock.map (·.module)}"
  unless stock.all (fun i => i.module == `SWScheduled || i.module == `IUDecoration || i.module == `FSTwist || i.module == `Init) do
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
