import Lean.CoreM
import Lean.Replay

/- Standalone audit driver. No new module is imported into the base environment.
   Stock modules and the authenticated frozen NTNNestedFamily provider are imported with trust level zero. -/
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
  let targets := [`ToralAbC.Nested.Graded.take_twice,
    `ToralAbC.Nested.Graded.pad_take,
    `ToralAbC.Nested.Graded.Roster.classify_extend,
    `ToralAbC.Nested.Graded.Roster.classify_onto,
    `ToralAbC.Nested.Graded.Roster.project_eq,
    `ToralAbC.Nested.Graded.Roster.display_project,
    `ToralAbC.Nested.Graded.Roster.level_card,
    `ToralAbC.Nested.Graded.Roster.empty_level,
    `ToralAbC.Nested.Graded.Roster.top_eq,
    `ToralAbC.Nested.Graded.Roster.terminal_project,
    `ToralAbC.Nested.Graded.Roster.truncate_display,
    `ToralAbC.Nested.Graded.Roster.truncate_project,
    `ToralAbC.Nested.Graded.Roster.truncate_id,
    `ToralAbC.Nested.Graded.Roster.truncate_comp,
    `ToralAbC.Nested.Graded.Roster.truncate_onto,
    `ToralAbC.Nested.Graded.splice_take,
    `ToralAbC.Nested.Graded.splice_suffix,
    `ToralAbC.Nested.Graded.splice_recover,
    `ToralAbC.Nested.Graded.Roster.append_display,
    `ToralAbC.Nested.Graded.Roster.fiber_card,
    `ToralAbC.Nested.Graded.Roster.adjacent_last,
    `ToralAbC.Nested.Graded.Roster.adjacent_append,
    `ToralAbC.Nested.Graded.Roster.adjacent_card,
    `ToralAbC.Nested.Graded.Roster.row_count,
    `ToralAbC.Nested.Graded.Roster.counts,
    `ToralAbC.Nested.Graded.scale_counts,
    `ToralAbC.Nested.Graded.scale_adjacent,
    `ToralAbC.Nested.Graded.scale_digit,
    `ToralAbC.Nested.Graded.first_inverse,
    `ToralAbC.Nested.Graded.first_pair,
    `ToralAbC.Nested.Graded.first_class,
    `ToralAbC.Nested.Graded.next_inverse,
    `ToralAbC.Nested.Graded.next_triple,
    `ToralAbC.Nested.Graded.next_class,
    `ToralAbC.Nested.Graded.next_q,
    `ToralAbC.Nested.Graded.two_rosters,
    `ToralAbC.Nested.Graded.first_read,
    `ToralAbC.Nested.Graded.first_at,
    `ToralAbC.Nested.Graded.next_read,
    `ToralAbC.Nested.Graded.inner_at,
    `ToralAbC.Nested.Graded.joined_at,
    `ToralAbC.Nested.Graded.joined_digits,
    `ToralAbC.Nested.Graded.original_class,
    `ToralAbC.Nested.Graded.product_class,
    `ToralAbC.Nested.Graded.birth_q,
    `ToralAbC.Nested.Graded.birth_class,
    `ToralAbC.Nested.Graded.joined_injective,
    `ToralAbC.Nested.Graded.original_count,
    `ToralAbC.Nested.Graded.product_count,
    `ToralAbC.Nested.Graded.birth_count,
    `ToralAbC.Nested.Graded.birth_refines,
    `ToralAbC.Nested.Graded.sibling_words,
    `ToralAbC.Nested.Graded.sibling_variation,
    `ToralAbC.Nested.Graded.carry_level,
    `ToralAbC.Nested.Graded.carry_letter,
    `ToralAbC.Nested.Graded.carry_inverse,
    `ToralAbC.Nested.Graded.carry_permutation,
    `ToralAbC.Nested.Graded.path_counts,
    `ToralAbC.Nested.Graded.book_first,
    `ToralAbC.Nested.Graded.book_next,
    `ToralAbC.Nested.Graded.path_first_at,
    `ToralAbC.Nested.Graded.path_word_at,
    `ToralAbC.Nested.Graded.path_odometer,
    `ToralAbC.Nested.Graded.path_original,
    `ToralAbC.Nested.Graded.path_product,
    `ToralAbC.Nested.Graded.path_birth,
    `ToralAbC.Nested.Graded.path_full,
    `ToralAbC.Nested.Graded.path_sibling,
    `ToralAbC.Nested.Graded.Roster.index_classify,
    `ToralAbC.Nested.Graded.Roster.index_project,
    `ToralAbC.Nested.Graded.Roster.index_truncate,
    `ToralAbC.Nested.Graded.chosen_first_digits,
    `ToralAbC.Nested.Graded.chosen_next_digits,
    `ToralAbC.Nested.Graded.chosen_fibers,
    `ToralAbC.Nested.Graded.path_q_project,
    `ToralAbC.Nested.Graded.path_birth_q,
    `ToralAbC.Nested.Graded.path_product_count,
    `ToralAbC.Nested.Graded.path_birth_count,
    `ToralAbC.Nested.Graded.configured_rosters]
  IO.println s!"stock roots {stock.map (·.module)}"
  unless stock.all (fun i => i.module == `NTNNestedFamily || i.module == `Init) do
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
