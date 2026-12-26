import IU221Sentence
import Lean.Util.CollectAxioms
open Lean IU16410 IU823FO IU222FO IU221FO
universe u

#check (@IU221FO.ls_cor_rhead.{u} :
  ∀ (M : Model.{u}), AD M → ∀ I e, Numbered M I e → ∀ a, IU222FO.Rows M I a →
    ∀ Y, Partition M Y → ∀ F, Into M I Y F →
      (∃ H G : M.obj, M.sub H I ∧ FiniteIn M H ∧ Into M H Y G ∧
        ∃ B : Real M, SitesOnly I e B ∧ ProductOpen I e B ∧ FairBound I e B ∧
          ∀ r, IU222FO.Rows M I r → ¬(∀ j, ArrayOpen I e B j r) →
            read M F (draw M I a r) = read M G (retain M H (draw M I a r))) ∧
      (∃ H G : M.obj, M.sub H I ∧ FiniteIn M H ∧ Into M H Y G ∧
        ∃ B : Real M, SitesOnly I e B ∧ ProductOpen I e B ∧ ProductDense I e B ∧
          ∀ r, IU222FO.Rows M I r → (∀ j, ArrayOpen I e B j r) →
            read M F (draw M I a r) = read M G (retain M H (draw M I a r))))
#check (@IU221FO.printed_221.{u} : ∀ M : Model.{u}, RawAD M → IU221FO.Printed M)
#check (@IU221FO.sentence_holds.{u} :
  ∀ (M : Model.{u}) (s : Nat → M.obj), IU221FO.sentence.{u}.holds M.mem s)
#print IU823FO.Model
#print IU823FO.RawAD
#print IU823FO.AD
#print IU823FO.Computes
#print IU823FO.Degree
#print IU823FO.Join
#print IU222FO.draw
#print IU222FO.DegreesAt
#print IU222FO.CountableIn
#print IU222FO.FiniteIn
#print IU221FO.Numbered
#print IU221FO.Partition
#print IU221FO.Into
#print IU221FO.Complete
#print IU221FO.SitesOnly
#print IU221FO.ProductOpen
#print IU221FO.FairBound
#print IU221FO.ProductDense
#print IU221FO.Head
#print IU221FO.Agrees
#print IU221FO.Printed
#print IU221FO.sentence
#check @IU221FO.countable_iff
#print axioms IU221FO.countable_iff
#check @IU221FO.complete_exists
#print axioms IU221FO.complete_exists
#check @IU221FO.table_exists
#print axioms IU221FO.table_exists
#check @IU221FO.local_lists
#print axioms IU221FO.local_lists
#check @IU221FO.unchanged
#print axioms IU221FO.unchanged
#check @IU221FO.category_local
#print axioms IU221FO.category_local
#check @IU221FO.category_link
#print axioms IU221FO.category_link
#check @IU221FO.category_head
#print axioms IU221FO.category_head
#check @IU221FO.positive_lists
#print axioms IU221FO.positive_lists
#check @IU221FO.uniform_lower
#print axioms IU221FO.uniform_lower
#check @IU221FO.fixed_filler
#print axioms IU221FO.fixed_filler
#check @IU221FO.saturation_thin
#print axioms IU221FO.saturation_thin
#check @IU221FO.fair_link
#print axioms IU221FO.fair_link
#check @IU221FO.fair_head
#print axioms IU221FO.fair_head
#check @IU221FO.descend
#print axioms IU221FO.descend
#check @IU221FO.graph_paste
#print axioms IU221FO.graph_paste
#check @IU221FO.retain_eq
#print axioms IU221FO.retain_eq
#check @IU221FO.fair_cylinders
#print axioms IU221FO.fair_cylinders
#check @IU221FO.fair_sites
#print axioms IU221FO.fair_sites
#check @IU221FO.category_sites
#print axioms IU221FO.category_sites
#check @IU221FO.sample_onto
#print axioms IU221FO.sample_onto
#check @IU221FO.fair_iff
#print axioms IU221FO.fair_iff
#check @IU221FO.paired_heads
#print axioms IU221FO.paired_heads
#check @IU221FO.ls_cor_rhead
#print axioms IU221FO.ls_cor_rhead
#check @IU221FO.printed_221
#print axioms IU221FO.printed_221
#check @IU221FO.Syntax.claimFormula
#print axioms IU221FO.Syntax.claimFormula
#check @IU221FO.sentence_closed
#print axioms IU221FO.sentence_closed
#check @IU221FO.head_body_iff
#print axioms IU221FO.head_body_iff
#check @IU221FO.heads_iff
#print axioms IU221FO.heads_iff
#check @IU221FO.sentence_iff
#print axioms IU221FO.sentence_iff
#check @IU221FO.sentence_holds
#print axioms IU221FO.sentence_holds

set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  for n in [`WholeRHead, `WholeProbability, `WholeGame, `IUPrintedFiniteSupport871,
      `RHead, `HeadInternalTransfer, `IUPrintedDegreeLaws855Fused] do
    if (env.getModuleIdx? n).isSome then throwError "unexpected import {n}"
  let mut todo : Array Name := #[]
  for n in [`IU221Coordinates, `IU221Classes, `IU221Fusion, `IU221Stability, `IU221CatLocal, `IU221Blend, `IU221Sections, `IU221Descent, `IU221Compact, `IU221DoubleCount, `IU221Average, `IU221Shifts, `IU221Screens, `IU221Saturate, `IU221Comparison, `IU221Lower, `IU221Filler, `IU221Fair, `IU221Product, `IU221Topology, `IU221Independence, `IU221Whole, `IU221MachineSyntax, `IU221DegreeSyntax, `IU221InputSyntax, `IU221CoverSyntax, `IU221Sentence] do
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
        d.toString.endsWith ".RawTapeDeterminacy" || d.toString == "IU823.TransitiveZF" then
      throwError "unexpected dependency {d}"
    if let some ci := env.find? d then
      for c in ci.getUsedConstantsAsSet do
        if !seen.contains c then todo := todo.push c
  for n in [``IU823FO.AD,``IU823FO.Wins,``IU823FO.degree,``IU823FO.join,``IU222FO.draw,``IU222FO.tail_degree,``IU821FO.positive_piece,``IU821FO.cat_strategy,``IU221FO.finite_preimage,``IU221FO.graph_paste,``IU221FO.table_exists,``IU221FO.complete_exists,``IU221FO.category_local,``IU221FO.category_link,``IU221FO.fixed_filler,``IU221FO.uniform_lower,``IU221FO.average,``IU221FO.double_count,``IU221FO.saturation_thin,``IU221FO.comparison,``IU221FO.from_fair,``IU221FO.from_category,``IU221FO.sample_onto,``IU221FO.fair_sites,``IU221FO.category_sites,``IU221FO.fair_iff,``IU221FO.product_dense,``IU221FO.retain_eq,``IU221FO.fair_cylinders,``IU221FO.local_lists,``IU821FO.printed_local_selection_821,``IU823FO.raw_ad_iff,``IU221FO.Syntax.instruction,``IU221FO.Syntax.claimFormula,``IU821FO.Uniform.gameFormula] do
    unless seen.contains n do throwError "missing dependency {n}"
    logInfo m!"USES {n}"
  logInfo m!"REACHABLE {seen.size}"

run_cmd do
  let env ← getEnv
  for (p,c) in [(``IU221FO.ls_cor_rhead,``IU221FO.paired_heads),
      (``IU221FO.ls_cor_rhead,``IU221FO.head_fair),
      (``IU221FO.ls_cor_rhead,``IU221FO.head_category),
      (``IU221FO.head_fair,``IU221FO.from_fair),
      (``IU221FO.head_fair,``IU221FO.restrict_degrees),
      (``IU221FO.head_category,``IU221FO.from_category),
      (``IU221FO.head_category,``IU221FO.restrict_degrees),
      (``IU221FO.paired_heads,``IU221FO.fair_head),
      (``IU221FO.paired_heads,``IU221FO.category_head),
      (``IU221FO.fair_head,``IU221FO.fair_link),
      (``IU221FO.fair_head,``IU221FO.descend),
      (``IU221FO.category_head,``IU221FO.category_link),
      (``IU221FO.category_head,``IU221FO.descend),
      (``IU221FO.descend,``IU221FO.finite_preimage),
      (``IU221FO.descend,``IU221FO.graph_paste),
      (``IU221FO.descend,``IU221FO.blend_degrees),
      (``IU221FO.fair_link,``IU221FO.positive_lists),
      (``IU221FO.fair_link,``IU221FO.uniform_lower),
      (``IU221FO.fair_link,``IU221FO.fixed_filler),
      (``IU221FO.fair_link,``IU221FO.saturation_thin),
      (``IU221FO.fair_link,``IU221FO.comparison),
      (``IU221FO.category_link,``IU221FO.category_local),
      (``IU221FO.category_link,``IU221FO.unchanged),
      (``IU221FO.category_local,``IU221FO.regular_lists),
      (``IU221FO.category_local,``IU221FO.no_breaks),
      (``IU221FO.category_local,``IU221FO.match_iff),
      (``IU221FO.regular_lists,``IU221FO.table_exists),
      (``IU221FO.regular_lists,``IU821FO.cat_strategy),
      (``IU221FO.positive_lists,``IU221FO.table_exists),
      (``IU221FO.positive_lists,``IU821FO.positive_piece),
      (``IU221FO.table_exists,``IU221FO.complete_exists),
      (``IU221FO.unchanged,``IU222FO.tail_degree),
      (``IU221FO.unchanged,``IU222FO.draw_congr),
      (``IU221FO.printed_221,``IU221FO.ls_cor_rhead),
      (``IU221FO.printed_221,``IU823FO.raw_ad_iff),
      (``IU221FO.sentence_holds,``IU221FO.sentence_iff),
      (``IU221FO.sentence_holds,``IU221FO.printed_221),
      (``IU221FO.sentence_iff,``IU821FO.Uniform.raw_games_iff),
      (``IU221FO.sentence_iff,``IU221FO.heads_iff),
      (``IU221FO.heads_iff,``IU221FO.head_body_iff)] do
    let some ci := env.find? p | throwError "missing declaration {p}"
    unless ci.getUsedConstantsAsSet.contains c do throwError "missing edge {p} to {c}"
    logInfo m!"EDGE {p} -> {c}"

run_cmd do
  let env ← getEnv
  let mut todo := #[``IU221FO.ls_cor_rhead]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let d := todo.back!
    todo := todo.pop
    if seen.contains d then continue
    seen := seen.insert d
    if d.toString.endsWith ".FullHistoryNaturalAD" || d.toString.endsWith ".NaturalAD" ||
        d.toString.endsWith ".RawTapeDeterminacy" || d.toString == "IU823.TransitiveZF" then
      throwError "unexpected dependency {d}"
    if let some ci := env.find? d then
      for c in ci.getUsedConstantsAsSet do
        if !seen.contains c then todo := todo.push c
  for n in [``IU823FO.AD,``IU823FO.Wins,``IU823FO.degree,``IU823FO.join,``IU222FO.draw,``IU222FO.tail_degree,``IU821FO.positive_piece,``IU821FO.cat_strategy,``IU221FO.finite_preimage,``IU221FO.graph_paste,``IU221FO.table_exists,``IU221FO.complete_exists,``IU221FO.category_local,``IU221FO.category_link,``IU221FO.fixed_filler,``IU221FO.uniform_lower,``IU221FO.average,``IU221FO.double_count,``IU221FO.saturation_thin,``IU221FO.comparison,``IU221FO.from_fair,``IU221FO.from_category,``IU221FO.sample_onto,``IU221FO.fair_sites,``IU221FO.category_sites,``IU221FO.fair_iff,``IU221FO.product_dense,``IU221FO.retain_eq] do
    unless seen.contains n do throwError "missing terminal dependency {n}"
    logInfo m!"TERMINAL USES {n}"
  logInfo m!"TERMINAL REACHABLE {seen.size}"
