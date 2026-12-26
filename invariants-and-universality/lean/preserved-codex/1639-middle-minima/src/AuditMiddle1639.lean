import ThreeLevelsAdd1639
import Lean.Util.FoldConsts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option pp.universes true
#check @IU1639.NamedGroup.Middle.named_three_levels
#check @IU1639.NamedGroup.Middle.minimum
#check @IU1639.NamedGroup.Middle.stage_list
#check @IU1639.NamedGroup.Middle.bounded_stage
#check @IU1639.NamedGroup.Middle.stage_receiver
#check @IU1639.NamedGroup.Middle.receive_all
#check @IU1639.NamedGroup.Middle.limit_map
#check @IU1639.NamedGroup.Middle.match_lifts
#check @IU1639.NamedGroup.Middle.coordinates
#check @IU1639.NamedGroup.Middle.reflect
#check @IU1639.NamedGroup.Middle.zero_word
#print IU1639.NamedGroup.Middle.NamedStatement
#print IU1639.NamedGroup.Middle.ThreeTruth
#print IU1639.NamedGroup.Middle.Prices
#print IU1639.NamedGroup.Middle.Attained
#print IU1639.NamedGroup.Middle.StageStatement
#print IU1639.NamedGroup.Middle.StageList
#print IU1639.NamedGroup.Middle.Realizes
#print IU1639.NamedGroup.Middle.tails
#print IU1639.NamedGroup.Middle.Matches
#check @IU1639.NamedGroup.signed_preparation
#check @IU1639.NamedGroup.in_realization
#print axioms IU1639.NamedGroup.Middle.Total
#print axioms IU1639.NamedGroup.Middle.max_pure
#print axioms IU1639.NamedGroup.Middle.shift_order
#print axioms IU1639.NamedGroup.Middle.bounded_coordinates
#print axioms IU1639.NamedGroup.Middle.sheet_comm
#print axioms IU1639.NamedGroup.Middle.sheet_root
#print axioms IU1639.NamedGroup.Middle.canvas_exists
#print axioms IU1639.NamedGroup.Middle.atStage
#print axioms IU1639.NamedGroup.Middle.assemble
#print axioms IU1639.NamedGroup.Middle.cover_at
#print axioms IU1639.NamedGroup.Middle.words
#print axioms IU1639.NamedGroup.Middle.word_mono
#print axioms IU1639.NamedGroup.Middle.word_z
#print axioms IU1639.NamedGroup.Middle.word_g
#print axioms IU1639.NamedGroup.Middle.finite_word
#print axioms IU1639.NamedGroup.Middle.collect
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.deg
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.mark
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.dye
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.self
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.skew
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.vanish
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.small
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.realize
#print axioms IU1639.NamedGroup.Middle.leading_indep
#print axioms IU1639.NamedGroup.Middle.coordinates
#print axioms IU1639.NamedGroup.Middle.cut
#print axioms IU1639.NamedGroup.Middle.merge
#print axioms IU1639.NamedGroup.Middle.cases_pt
#print axioms IU1639.NamedGroup.Middle.commute_pt
#print axioms IU1639.NamedGroup.Middle.finite_span
#print axioms IU1639.NamedGroup.Middle.finite_test
#print axioms IU1639.NamedGroup.Middle.handles_exists
#print axioms IU1639.NamedGroup.Middle.Rows
#print axioms IU1639.NamedGroup.Middle.max_rows
#print axioms IU1639.NamedGroup.Middle.row_below
#print axioms IU1639.NamedGroup.Middle.torsion
#print axioms IU1639.NamedGroup.Middle.basis_covers
#print axioms IU1639.NamedGroup.Middle.Projection.at_zero
#print axioms IU1639.NamedGroup.Middle.Projection.zero_center
#print axioms IU1639.NamedGroup.Middle.Projection.cut_value
#print axioms IU1639.NamedGroup.Middle.Projection.local_center
#print axioms IU1639.NamedGroup.Middle.Projection.degree
#print axioms IU1639.NamedGroup.Middle.Projection.Basis
#print axioms IU1639.NamedGroup.Middle.Projection.basis
#print axioms IU1639.NamedGroup.Middle.limit_map
#print axioms IU1639.NamedGroup.Middle.topPower
#print axioms IU1639.NamedGroup.Middle.choose_root
#print axioms IU1639.NamedGroup.Middle.agree_into
#print axioms IU1639.NamedGroup.Middle.central_into
#print axioms IU1639.NamedGroup.Middle.match_lifts
#print axioms IU1639.NamedGroup.Middle.Universal
#print axioms IU1639.NamedGroup.Middle.universal
#print axioms IU1639.NamedGroup.Middle.Handles
#print axioms IU1639.NamedGroup.Middle.cyclic_killed
#print axioms IU1639.NamedGroup.Middle.same
#print axioms IU1639.NamedGroup.Middle.flipEq
#print axioms IU1639.NamedGroup.Middle.joinEq
#print axioms IU1639.NamedGroup.Middle.mulEq
#print axioms IU1639.NamedGroup.Middle.invEq
#print axioms IU1639.NamedGroup.Middle.commEq
#print axioms IU1639.NamedGroup.Middle.by_pieces
#print axioms IU1639.NamedGroup.Middle.Dense
#print axioms IU1639.NamedGroup.Middle.pick
#print axioms IU1639.NamedGroup.Middle.pullEq
#print axioms IU1639.NamedGroup.Middle.leftComm
#print axioms IU1639.NamedGroup.Middle.rightComm
#print axioms IU1639.NamedGroup.Middle.modCenter
#print axioms IU1639.NamedGroup.Middle.Projection
#print axioms IU1639.NamedGroup.Middle.project_exists
#print axioms IU1639.NamedGroup.Middle.StageList
#print axioms IU1639.NamedGroup.Middle.stage_list
#print axioms IU1639.NamedGroup.Middle.pairEq
#print axioms IU1639.NamedGroup.Middle.pair_elim
#print axioms IU1639.NamedGroup.Middle.pair_intro
#print axioms IU1639.NamedGroup.Middle.pairValue
#print axioms IU1639.NamedGroup.Middle.axis
#print axioms IU1639.NamedGroup.Middle.axis_eq
#print axioms IU1639.NamedGroup.Middle.axis_comm
#print axioms IU1639.NamedGroup.Middle.localClass
#print axioms IU1639.NamedGroup.Middle.mix_stages
#print axioms IU1639.NamedGroup.Middle.Bounds
#print axioms IU1639.NamedGroup.Middle.active_bounds
#print axioms IU1639.NamedGroup.Middle.local_bounds
#print axioms IU1639.NamedGroup.Middle.model_roster
#print axioms IU1639.NamedGroup.Middle.stage_of_map
#print axioms IU1639.NamedGroup.Middle.span
#print axioms IU1639.NamedGroup.Middle.basic
#print axioms IU1639.NamedGroup.Middle.move
#print axioms IU1639.NamedGroup.Middle.smaller
#print axioms IU1639.NamedGroup.Middle.span_le
#print axioms IU1639.NamedGroup.Middle.added
#print axioms IU1639.NamedGroup.Middle.Indep
#print axioms IU1639.NamedGroup.Middle.independent_insert
#print axioms IU1639.NamedGroup.Middle.chain_mem
#print axioms IU1639.NamedGroup.Middle.independent_union
#print axioms IU1639.NamedGroup.Middle.level
#print axioms IU1639.NamedGroup.Middle.level_anti
#print axioms IU1639.NamedGroup.Middle.level_mem
#print axioms IU1639.NamedGroup.Middle.before
#print axioms IU1639.NamedGroup.Middle.leading
#print axioms IU1639.NamedGroup.Middle.zero_coeff
#print axioms IU1639.NamedGroup.Middle.leading.exists
#print axioms IU1639.NamedGroup.Middle.leading.neg
#print axioms IU1639.NamedGroup.Middle.leading.reduce
#print axioms IU1639.NamedGroup.Middle.Pivot
#print axioms IU1639.NamedGroup.Middle.Pivot.top
#print axioms IU1639.NamedGroup.Middle.Pivot.unique
#print axioms IU1639.NamedGroup.Middle.pivot_exists
#print axioms IU1639.NamedGroup.Middle.Pivot.divide
#print axioms IU1639.NamedGroup.Middle.Projection.value
#print axioms IU1639.NamedGroup.Middle.Projection.respects
#print axioms IU1639.NamedGroup.Middle.Projection.center
#print axioms IU1639.NamedGroup.Middle.Projection.value.mono
#print axioms IU1639.NamedGroup.Middle.Projection.value.change
#print axioms IU1639.NamedGroup.Middle.Projection.value.unique
#print axioms IU1639.NamedGroup.Middle.Projection.value.mul
#print axioms IU1639.NamedGroup.Middle.Projection.value.inv
#print axioms IU1639.NamedGroup.Middle.Projection.value.zpow
#print axioms IU1639.NamedGroup.Middle.Projection.value.pow
#print axioms IU1639.NamedGroup.Middle.Projection.chart
#print axioms IU1639.NamedGroup.Middle.Projection.anti
#print axioms IU1639.NamedGroup.Middle.Projection.enters
#print axioms IU1639.NamedGroup.Middle.Pure
#print axioms IU1639.NamedGroup.Middle.new_coefficient
#print axioms IU1639.NamedGroup.Middle.pure_add
#print axioms IU1639.NamedGroup.Middle.pure_union
#print axioms IU1639.NamedGroup.Middle.Slice
#print axioms IU1639.NamedGroup.Middle.sliceEq
#print axioms IU1639.NamedGroup.Middle.slice_size
#print axioms IU1639.NamedGroup.Middle.form_kill
#print axioms IU1639.NamedGroup.Middle.slice_bounds
#print axioms IU1639.NamedGroup.Middle.into
#print axioms IU1639.NamedGroup.Middle.reflect
#print axioms IU1639.NamedGroup.Middle.ord
#print axioms IU1639.NamedGroup.Middle.rel
#print axioms IU1639.NamedGroup.Middle.relN
#print axioms IU1639.NamedGroup.Middle.rel_one
#print axioms IU1639.NamedGroup.Middle.Fixed
#print axioms IU1639.NamedGroup.Middle.stabilize
#print axioms IU1639.NamedGroup.Middle.Legal
#print axioms IU1639.NamedGroup.Middle.Legal.sub
#print axioms IU1639.NamedGroup.Middle.Attains
#print axioms IU1639.NamedGroup.Middle.Attains.bound
#print axioms IU1639.NamedGroup.Middle.Fixed.combine
#print axioms IU1639.NamedGroup.Middle.ceiling
#print axioms IU1639.NamedGroup.Middle.fib
#print axioms IU1639.NamedGroup.Middle.pt
#print axioms IU1639.NamedGroup.Middle.pt_iff
#print axioms IU1639.NamedGroup.Middle.pt_mul
#print axioms IU1639.NamedGroup.Middle.pointHom
#print axioms IU1639.NamedGroup.Middle.Realizes
#print axioms IU1639.NamedGroup.Middle.Realizes.arrow
#print axioms IU1639.NamedGroup.Middle.value_of_local
#print axioms IU1639.NamedGroup.Middle.Selects
#print axioms IU1639.NamedGroup.Middle.select_images
#print axioms IU1639.NamedGroup.Middle.Selects.preserves
#print axioms IU1639.NamedGroup.Middle.Selects.product
#print axioms IU1639.NamedGroup.Middle.Selects.central
#print axioms IU1639.NamedGroup.Middle.Canvas
#print axioms IU1639.NamedGroup.Middle.sheet
#print axioms IU1639.NamedGroup.Middle.raw_point
#print axioms IU1639.NamedGroup.Middle.purePoint
#print axioms IU1639.NamedGroup.Middle.pure_read
#print axioms IU1639.NamedGroup.Middle.pure_cases
#print axioms IU1639.NamedGroup.Middle.raw
#print axioms IU1639.NamedGroup.Middle.constant
#print axioms IU1639.NamedGroup.Middle.sheet_read
#print axioms IU1639.NamedGroup.Middle.sheet_cases
#print axioms IU1639.NamedGroup.Middle.point_bounds
#print axioms IU1639.NamedGroup.Middle.sequence_size
#print axioms IU1639.NamedGroup.Middle.eventually
#print axioms IU1639.NamedGroup.Middle.tail_intro
#print axioms IU1639.NamedGroup.Middle.split_tail
#print axioms IU1639.NamedGroup.Middle.tail_two
#print axioms IU1639.NamedGroup.Middle.tails
#print axioms IU1639.NamedGroup.Middle.tails_constant
#print axioms IU1639.NamedGroup.Middle.pi_bounds
#print axioms IU1639.NamedGroup.Middle.NamedStatement
#print axioms IU1639.NamedGroup.Middle.StageStatement
#print axioms IU1639.NamedGroup.Middle.stage_statement
#print axioms IU1639.NamedGroup.Middle.named_three_levels
#print axioms IU1639.NamedGroup.Middle.Attained
#print axioms IU1639.NamedGroup.Middle.attained
#print axioms IU1639.NamedGroup.Middle.Prices
#print axioms IU1639.NamedGroup.Middle.prices
#print axioms IU1639.NamedGroup.Middle.below_forbidden
#print axioms IU1639.NamedGroup.Middle.ThreeTruth
#print axioms IU1639.NamedGroup.Middle.whole_truth
#print axioms IU1639.NamedGroup.Middle.middle_truth
#print axioms IU1639.NamedGroup.Middle.graphZ
#print axioms IU1639.NamedGroup.Middle.letters
#print axioms IU1639.NamedGroup.Middle.activeAt
#print axioms IU1639.NamedGroup.Middle.Matches
#print axioms IU1639.NamedGroup.Middle.prodClass
#print axioms IU1639.NamedGroup.Middle.Matches.cent
#print axioms IU1639.NamedGroup.Middle.Matches.kill
#print axioms IU1639.NamedGroup.Middle.trace_span
#print axioms IU1639.NamedGroup.Middle.zero_word
#print axioms IU1639.NamedGroup.Middle.receive_all
#print axioms IU1639.NamedGroup.Middle.stage_receiver
#print axioms IU1639.NamedGroup.Middle.bounded_stage
#print axioms IU1639.NamedGroup.Middle.upper
#print axioms IU1639.NamedGroup.Middle.minimum
#print axioms IU1639.NamedGroup.Middle.trace
#print axioms IU1639.NamedGroup.Middle.trace_down
#print axioms IU1639.NamedGroup.Middle.trace_of_center
#print axioms IU1639.NamedGroup.Middle.lift_span
#print axioms IU1639.NamedGroup.Middle.hit
#print axioms IU1639.NamedGroup.Middle.Agrees
#print axioms IU1639.NamedGroup.Middle.trace_fun
#print axioms IU1639.NamedGroup.Middle.Canvas.mk
#print axioms IU1639.NamedGroup.Middle.Canvas.small
#print axioms IU1639.NamedGroup.Middle.Canvas.D
#print axioms IU1639.NamedGroup.Middle.Canvas.ct
#print axioms IU1639.NamedGroup.Middle.Canvas.read
#print axioms IU1639.NamedGroup.Middle.Canvas.localize
#print axioms IU1639.NamedGroup.Middle.Canvas.root
#print axioms IU1639.NamedGroup.Middle.Canvas.receive
#print axioms IU1639.NamedGroup.Middle.Bounds.mk
#print axioms IU1639.NamedGroup.Middle.Bounds.two
#print axioms IU1639.NamedGroup.Middle.Bounds.powers
#print axioms IU1639.NamedGroup.Middle.Bounds.derived
#print axioms IU1639.NamedGroup.Middle.Projection.mk
#print axioms IU1639.NamedGroup.Middle.Projection.π
#print axioms IU1639.NamedGroup.Middle.Projection.J
#print axioms IU1639.NamedGroup.Middle.Projection.test
#print axioms IU1639.NamedGroup.Middle.Projection.faithful
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.mk
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.S
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.hi
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.total
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.g
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.val
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.central
#print axioms IU1639.NamedGroup.Middle.Projection.Basis.divides
#print axioms IU1639.NamedGroup.Middle.Matches.mk
#print axioms IU1639.NamedGroup.Middle.Matches.two
#print axioms IU1639.NamedGroup.Middle.Matches.central
#print axioms IU1639.NamedGroup.Middle.Matches.comm
#print axioms IU1639.NamedGroup.Middle.Matches.power
#print axioms IU1639.NamedGroup.Middle.Rows.mk
#print axioms IU1639.NamedGroup.Middle.Rows.exists_pivot
#print axioms IU1639.NamedGroup.Middle.Rows.apart
#print axioms IU1639.NamedGroup.Middle.Realizes.mk
#print axioms IU1639.NamedGroup.Middle.Realizes.mul
#print axioms IU1639.NamedGroup.Middle.Realizes.localEq

open Lean in
run_cmd do
  let env ← getEnv
  let base := `IU1639.NamedGroup.Middle
  let root := base ++ `named_three_levels
  let localNames : List Name := [
    `stage_statement, `stage_list, `bounded_stage, `stage_receiver,
    `upper, `minimum, `prices, `middle_truth, `whole_truth, `below_forbidden, `attained,
    `stage_of_map, `Realizes.arrow, `receive_all, `limit_map, `reflect,
    `Projection.basis, `coordinates, `bounded_coordinates, `pure_add, `pivot_exists,
    `leading_indep, `basis_covers, `match_lifts, `Projection.Basis.realize,
    `choose_root, `handles_exists, `slice_bounds, `canvas_exists,
    `select_images, `trace_fun, `zero_word, `collect, `hit, `mix_stages, `assemble]
  let deps : List Name := [
    `IU1639.NamedGroup.cohen_comparisons, `IU1639.NamedGroup.named_middle_lower,
    `IU1639.NamedGroup.exact_first, `IU1639.NamedGroup.exact_last, `IU1639.NamedGroup.Wminimum,
    `IU1639.NamedGroup.eventual_graphs, `IU1639.NamedGroup.Abelian.embed,
    `IU1639.NamedGroup.Fiber.lift_map, `IU1639.NamedGroup.Fiber.realize_map,
    `IU1639.stage_decoder, `IU1631.exactTransfer, `IU1638.cohen,
    `IU.Root.Ch17.JointGroups.formsOnCyclicSums_generator]
  let mut seen : NameSet := {}
  let mut work := [root]
  for _ in [:150000] do
    let n :: ns := work | break
    work := ns
    if seen.contains n then continue
    seen := seen.insert n
    if (`IU1639).isPrefixOf n then
      let some d := env.find? n | throwError "missing {n}"
      for c in d.getUsedConstantsAsSet do
        work := c :: work
  unless work.isEmpty do throwError "unfinished traversal"
  for t in deps ++ localNames.map (base ++ ·) do
    unless seen.contains t do throwError "unreachable {t} from {root}"
    logInfo m!"{root} uses {t}"
