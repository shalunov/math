import HeadInternalTransfer
import Lean.Util.CollectAxioms

open Lean IU823 InternalRHead
open InvariantsUniversality.Chapter8.DegreeObstructions (ActualDegrees actualDegree)
open InvariantsUniversality.Chapter8

#check (@InternalRHead.infinite_capture :
  ∀ {M : IU823.U} (Z : IU823.TransitiveZF M), IU823.AD M → InternalRHead.InfiniteCapture Z)
#check @InternalRHead.ls_cor_rhead
#check @InternalRHead.fair_strategy
#check @InternalRHead.category_strategy
#check @InternalRHead.game_sides
#check @InternalRHead.read_classes
#check @InternalRHead.local_agreement
#check @InternalRHead.category_whole
#check @InternalRHead.category_capture
#check @InternalRHead.fair_lists
#check @InternalRHead.asAD
#check @InternalRHead.complete_relation
#check @InternalRHead.fair_product_lists
#check @InternalRHead.fair_splice_sections
#check @InternalRHead.positive_window
#check @InternalRHead.uniform_lower
#check @InternalRHead.Window.average
#check @InternalRHead.Window.positive_bond
#check @InternalRHead.positive_links
#check @InternalRHead.positive_capture
#check @InternalRHead.fair_capture
#print axioms InternalRHead.category_capture
#print axioms InternalRHead.fair_capture
#print axioms InternalRHead.infinite_capture
#print axioms InternalRHead.ls_cor_rhead
#check @internal_games
#check @ban_cost
#check @budget_sum
#check @clopen_ban
#check @total_response
#check @finite_both
#check @game_spec
#check @selectionGame
#check @trace_iff_head
#check @whole_class
#check @transfer
#check @of_capture
#check @classList
#check @common
#check @fair_test
#check @category_test
#check @draw_original
#check @finite_changes
#print axioms InternalRHead.internal_games
#print axioms InternalRHead.transfer
#print axioms InternalRHead.trace_iff_head
#print axioms InternalRHead.finite_both
#print axioms InternalRHead.selectionGame
#print axioms InternalRHead.fair_test
#print axioms InternalRHead.category_test

section
variable {M : U} {Z : TransitiveZF M} {I : Type} {A : SortM Z I}
  {S : Setoid (R M)} {hS : Internal Z S}
  (e : Numbering A) (a : Samples A) (f : Output A hS)
  (cnt : CountableClasses Z S) (ad : AD M)

#check (ls_cor_rhead Z ad e a hS cnt f :
  (∃ (F : Finset I) (g : Output (subIndex A F) hS), ∃ w : Cover M, Valid e .fair w ∧
    ∀ r : Samples A, Good e .fair w (arr r) → f (draw a r) = g (keep F (draw a r))) ∧
  (∃ (F : Finset I) (g : Output (subIndex A F) hS), ∃ w : Cover M, Valid e .category w ∧
    ∀ r : Samples A, Good e .category w (arr r) → f (draw a r) = g (keep F (draw a r))))

#check (trace_iff_head e a f :
  ∀ m, (∃ (F : Finset I) (g : (↥F → ActualDegrees) → Quotient S),
    Typically e m (fun r => f (draw a r) = g (fun i : ↥F =>
      actualDegree (MissingMass.join ((a i.val).val,(r i.val).val))))) ↔
      (∃ (F : Finset I) (g : Output (subIndex A F) hS),
        Typically e m (fun r => f (draw a r) = g (keep F (draw a r)))))
end

set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  for n in [`WholeRHead, `WholeProbability, `WholeGame, `IUPrintedFiniteSupport871, `RHead] do
    if (env.getModuleIdx? n).isSome then throwError "unexpected import {n}"
  let mut todo : Array Name := #[]
  for n in [`HeadReplies, `HeadOpenCodes, `HeadBanUnion, `HeadFairSide, `HeadBlocks, `HeadRequirements, `HeadFusion, `HeadCategorySide, `HeadReading, `HeadSeparation, `HeadPairedSteps, `HeadLocalCapture, `HeadOpenSections, `HeadSpliceSections, `HeadLayout, `HeadPackedSections, `HeadCategoryCapture, `HeadFiniteBans, `HeadBanSchedule, `HeadReachable, `HeadFairLists, `HeadModelBridge, `HeadListRelation, `HeadFairSelector, `HeadDenseNumbering, `HeadPackingLaw, `HeadPackOpen, `HeadProductLists, `HeadSectionTests, `HeadTapeSplice, `HeadSectionMass, `HeadFairSections, `HeadSaturation, `HeadFlipCodes, `HeadPositive, `HeadTwoSigns, `HeadBonds, `HeadShiftTree, `HeadShiftCost, `HeadLowerBound, `HeadAveraging, `HeadPositiveFibres, `HeadInternalTransfer] do
    let some i := env.getModuleIdx? n | throwError "missing module {n}"
    let decls := env.header.moduleData[i.toNat]!.constNames
    if decls.isEmpty then throwError "empty {n}"
    for d in decls do
      let some ci := env.find? d | throwError "missing constant {d}"
      if ci.isAxiom then throwError "new axiom {d}"
      let ax ← collectAxioms d
      if !ax.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) then
        throwError "unexpected axioms {d} {ax}"
      logInfo m!"AX {d} {ax}"
    todo := todo ++ decls
    logInfo m!"MODULE {n} {decls.size}"
  logInfo m!"TOTAL {todo.size}"
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let d := todo.back!
    todo := todo.pop
    if seen.contains d then continue
    seen := seen.insert d
    if d.toString.endsWith ".FullHistoryNaturalAD" || d.toString.endsWith ".NaturalAD" ||
        d.toString.endsWith ".RawTapeDeterminacy" then
      throwError "ambient determinacy dependency {d}"
    if let some ci := env.find? d then
      for c in ci.getUsedConstantsAsSet do
        if !seen.contains c then todo := todo.push c
  for n in [``IU823.AD,``IU823.Wins,``IU823.deg,``actualDegree,``MissingMass.join,
      ``InvariantsUniversality.JPCube.fairHaar,``MeasureTheory.Measure.infinitePi,
      ``IU821Internal.printed_local_selection_measure_821] do
    unless seen.contains n do throwError "missing dependency {n}"
    logInfo m!"USES {n}"
  logInfo m!"REACHABLE {seen.size}"

run_cmd do
  let env ← getEnv
  for (p,c) in [(``InternalRHead.ls_cor_rhead,``InternalRHead.infinite_capture),
      (``InternalRHead.ls_cor_rhead,``InternalRHead.transfer),
      (``InternalRHead.infinite_capture,``InternalRHead.fair_capture),
      (``InternalRHead.infinite_capture,``InternalRHead.category_capture),
      (``InternalRHead.fair_capture,``InternalRHead.positive_links),
      (``InternalRHead.fair_capture,``InternalRHead.positive_capture),
      (``InternalRHead.positive_links,``InternalRHead.positive_window),
      (``InternalRHead.positive_links,``InternalRHead.uniform_lower),
      (``InternalRHead.positive_links,``InternalRHead.Window.average),
      (``InternalRHead.positive_links,``InternalRHead.Window.positive_bond),
      (``InternalRHead.positive_links,``InternalRHead.offset_draw),
      (``InternalRHead.positive_window,``InternalRHead.window_piece),
      (``InternalRHead.positive_window,``InternalRHead.double_relation),
      (``InternalRHead.window_piece,``InternalRHead.asZF),
      (``InternalRHead.window_piece,``InternalRHead.asAD),
      (``InternalRHead.window_piece,``IU821Internal.positive_piece),
      (``InternalRHead.uniform_lower,``InternalRHead.Window.low_limit),
      (``InternalRHead.uniform_lower,``InternalRHead.Window.escape_internal),
      (``InternalRHead.uniform_lower,``InternalRHead.finite_changes),
      (``InternalRHead.category_capture,``InternalRHead.whole_class),
      (``InternalRHead.category_capture,``InternalRHead.category_whole),
      (``InternalRHead.category_whole,``InternalRHead.local_agreement),
      (``InternalRHead.category_whole,``InternalRHead.packed_sections),
      (``InternalRHead.category_whole,``InternalRHead.splice_sections),
      (``InternalRHead.category_whole,``InternalRHead.category_strategy),
      (``InternalRHead.local_agreement,``InternalRHead.separate_impossible),
      (``InternalRHead.separate_impossible,``InternalRHead.finite_changes),
      (``InternalRHead.separate_impossible,``InternalRHead.record_matches),
      (``InternalRHead.fair_product_lists,``InternalRHead.conull_tape_lists),
      (``InternalRHead.conull_tape_lists,``IU821Internal.printed_local_selection_measure_821),
      (``InternalRHead.fair_splice_sections,``InternalRHead.exceptional_code),
      (``InternalRHead.transfer,``InternalRHead.of_capture),
      (``InternalRHead.transfer,``InternalRHead.finite_both),
      (``InternalRHead.of_capture,``InternalRHead.common),
      (``InternalRHead.of_capture,``InternalRHead.reflectHead),
      (``InternalRHead.of_capture,``InternalRHead.splice_draw),
      (``InternalRHead.reflectHead,``InternalRHead.graphDescent),
      (``InternalRHead.trace_iff_head,``InternalRHead.reflectHead),
      (``InternalRHead.common,``InternalRHead.meet_fair),
      (``InternalRHead.common,``InternalRHead.meet_category),
      (``InternalRHead.meet_fair,``InternalRHead.limit_point),
      (``InternalRHead.meet_category,``InternalRHead.limit_point),
      (``InternalRHead.internal_games,``InternalRHead.total_response),
      (``InternalRHead.internal_games,``InternalRHead.fairGame),
      (``InternalRHead.internal_games,``InternalRHead.selectionGame),
      (``InternalRHead.fairGame,``InternalRHead.codedWin),
      (``InternalRHead.selectionGame,``InternalRHead.game_code),
      (``InternalRHead.fair_test,``InternalRHead.mass_hits),
      (``InternalRHead.category_test,``InternalRHead.cylinder_basis)] do
    let some ci := env.find? p | throwError "missing declaration {p}"
    unless ci.getUsedConstantsAsSet.contains c do throwError "missing edge {p} to {c}"
    logInfo m!"EDGE {p} -> {c}"

run_cmd do
  let env ← getEnv
  let mut todo := #[``InternalRHead.ls_cor_rhead]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let d := todo.back!
    todo := todo.pop
    if seen.contains d then continue
    seen := seen.insert d
    if d.toString.endsWith ".FullHistoryNaturalAD" || d.toString.endsWith ".NaturalAD" ||
        d.toString.endsWith ".RawTapeDeterminacy" then
      throwError "ambient determinacy dependency {d}"
    if let some ci := env.find? d then
      for c in ci.getUsedConstantsAsSet do
        if !seen.contains c then todo := todo.push c
  for n in [``IU823.AD,``IU823.Wins,``actualDegree,``MissingMass.join,
      ``InvariantsUniversality.JPCube.fairHaar,``MeasureTheory.Measure.infinitePi,
      ``IU821Internal.positive_piece, ``InternalRHead.transfer,``InternalRHead.finite_both,
      ``InternalRHead.common,``InternalRHead.graphDescent,``InternalRHead.positive_capture,
      ``InternalRHead.category_capture,``InternalRHead.record_matches,
      ``InternalRHead.finite_changes] do
    unless seen.contains n do throwError "missing terminal dependency {n}"
    logInfo m!"TERMINAL USES {n}"
  logInfo m!"TERMINAL REACHABLE {seen.size}"

