import HeadJoint
import Lean.Util.CollectAxioms

open Lean IU823 InternalRHead
open InvariantsUniversality.Chapter8.DegreeObstructions (ActualDegrees actualDegree)
open InvariantsUniversality.Chapter8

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
  (cnt : CountableClasses Z S) (cap : InfiniteCapture Z)

#check (transfer cap e a cnt f :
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
  for n in [`HeadFunctions, `HeadDegrees, `HeadTypical, `HeadDescent, `HeadPatterns, `HeadBranch, `HeadCategory, `HeadFair, `HeadSplice, `HeadLists, `HeadSelection, `HeadValidity, `HeadBoundary, `HeadBans, `HeadJoint] do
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
      ``residual] do
    unless seen.contains n do throwError "missing dependency {n}"
    logInfo m!"USES {n}"
  logInfo m!"REACHABLE {seen.size}"

run_cmd do
  let env ← getEnv
  for (p,c) in [(``InternalRHead.transfer,``InternalRHead.of_capture),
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

