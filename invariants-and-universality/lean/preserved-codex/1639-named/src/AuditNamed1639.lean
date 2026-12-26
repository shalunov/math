import NamedEntry1639
import Lean.Util.FoldConsts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option pp.universes true
#check @IU1639.NamedGroup.signed_preparation
#check @IU1639.NamedGroup.cohen_comparisons
#check @IU1639.NamedGroup.in_realization
#check @IU1639.NamedGroup.ordinary_rows
#check @IU1639.NamedGroup.bounded_sections
#check @IU1639.NamedGroup.eventual_graphs
#check @IU1639.NamedGroup.abelian_sections
#check @IU1639.NamedGroup.exact_first
#check @IU1639.NamedGroup.Wfamily_iff
#check @IU1639.NamedGroup.Wminimum
#check @IU1639.NamedGroup.Abelian.embed
#check @IU1639.NamedGroup.exact_last
#check @IU1639.NamedGroup.named_middle_lower
#check @IU1639.NamedGroup.Fiber.arrow_iff
#check @IU1639.NamedGroup.Fiber.model_iff
#check @IU1639.NamedGroup.covers_names
#print IU1639.NamedGroup.groupTest
#print IU1639.NamedGroup.arrowTest
#print IU1639.NamedGroup.modelTest
#print IU1639.NamedGroup.Covers
#print IU1639.NamedGroup.Family
#print IU1639.NamedGroup.Comparisons
#print IU1639.NamedGroup.WcoversGroups
#print IU1639.NamedGroup.WleastGroups
#print IU1639.NamedGroup.SetComparisons
#print IU1639.NamedGroup.price
#print IU1639.NamedGroup.Exact
#print IU1639.NamedGroup.Fiber.Local
#print axioms IU1639.NamedGroup.Abelian.image_eq
#print axioms IU1639.NamedGroup.Abelian.embed
#print axioms IU1639.NamedGroup.Abelian.target_model
#print axioms IU1639.NamedGroup.Abelian.local_host
#print axioms IU1639.NamedGroup.diagonal
#print axioms IU1639.NamedGroup.diagonal_valid
#print axioms IU1639.NamedGroup.complete_table
#print axioms IU1639.NamedGroup.all_tables
#print axioms IU1639.NamedGroup.pos_budget
#print axioms IU1639.NamedGroup.table_count
#print axioms IU1639.NamedGroup.cohen_upper
#print axioms IU1639.NamedGroup.price
#print axioms IU1639.NamedGroup.price_eq
#print axioms IU1639.NamedGroup.in_realization
#print axioms IU1639.NamedGroup.Comparisons
#print axioms IU1639.NamedGroup.Comparisons.sets
#print axioms IU1639.NamedGroup.cohen_comparisons
#print axioms IU1639.NamedGroup.transport_pattern
#print axioms IU1639.NamedGroup.power_pattern
#print axioms IU1639.NamedGroup.detected_repeated
#print axioms IU1639.NamedGroup.detected_exceptional
#print axioms IU1639.NamedGroup.Abelian.adjoin
#print axioms IU1639.NamedGroup.Abelian.larger
#print axioms IU1639.NamedGroup.Abelian.Good.new_link
#print axioms IU1639.NamedGroup.Abelian.extend
#print axioms IU1639.NamedGroup.Abelian.empty_good
#print axioms IU1639.NamedGroup.Abelian.same_mix
#print axioms IU1639.NamedGroup.Abelian.mix_table
#print axioms IU1639.NamedGroup.Abelian.global_host
#print axioms IU1639.NamedGroup.exact_first
#print axioms IU1639.NamedGroup.decoder
#print axioms IU1639.NamedGroup.reads
#print axioms IU1639.NamedGroup.graph_budget
#print axioms IU1639.NamedGroup.lower_of_congruence
#print axioms IU1639.NamedGroup.Table
#print axioms IU1639.NamedGroup.Arrow
#print axioms IU1639.NamedGroup.table
#print axioms IU1639.NamedGroup.push
#print axioms IU1639.NamedGroup.groupTest
#print axioms IU1639.NamedGroup.modelTest
#print axioms IU1639.NamedGroup.arrowTest
#print axioms IU1639.NamedGroup.map_group
#print axioms IU1639.NamedGroup.map_model
#print axioms IU1639.NamedGroup.map_arrow
#print axioms IU1639.NamedGroup.Covers
#print axioms IU1639.NamedGroup.Family
#print axioms IU1639.NamedGroup.number
#print axioms IU1639.NamedGroup.readLaws
#print axioms IU1639.NamedGroup.read_table
#print axioms IU1639.NamedGroup.read_laws
#print axioms IU1639.NamedGroup.covers_names
#print axioms IU1639.NamedGroup.Wmake
#print axioms IU1639.NamedGroup.Wlists
#print axioms IU1639.NamedGroup.Wfamily_iff
#print axioms IU1639.NamedGroup.Wnumber_eq
#print axioms IU1639.NamedGroup.Wminimum
#print axioms IU1639.NamedGroup.WlowerGroups
#print axioms IU1639.NamedGroup.WleastGroups
#print axioms IU1639.NamedGroup.Wlower_of_local
#print axioms IU1639.NamedGroup.Wleast_of_local
#print axioms IU1639.NamedGroup.SetComparisons
#print axioms IU1639.NamedGroup.GroupKey
#print axioms IU1639.NamedGroup.storeGroup
#print axioms IU1639.NamedGroup.readGroup
#print axioms IU1639.NamedGroup.read_store
#print axioms IU1639.NamedGroup.match_group
#print axioms IU1639.NamedGroup.hostTest
#print axioms IU1639.NamedGroup.host_iff
#print axioms IU1639.NamedGroup.readMap
#print axioms IU1639.NamedGroup.WcoversGroups
#print axioms IU1639.NamedGroup.WfamilyGroups
#print axioms IU1639.NamedGroup.Wvalid
#print axioms IU1639.NamedGroup.Wextract
#print axioms IU1639.NamedGroup.arrow_range
#print axioms IU1639.NamedGroup.arrow_unique
#print axioms IU1639.NamedGroup.Roster.functional
#print axioms IU1639.NamedGroup.Roster.image
#print axioms IU1639.NamedGroup.positive_difference
#print axioms IU1639.NamedGroup.small_family_two
#print axioms IU1639.NamedGroup.named_last_lower
#print axioms IU1639.NamedGroup.exact_last
#print axioms IU1639.NamedGroup.Fiber.common
#print axioms IU1639.NamedGroup.Fiber.Local
#print axioms IU1639.NamedGroup.Fiber.Local.injective
#print axioms IU1639.NamedGroup.Fiber.realize_map
#print axioms IU1639.NamedGroup.Fiber.image_point
#print axioms IU1639.NamedGroup.Fiber.lift_map
#print axioms IU1639.NamedGroup.Fiber.arrow_iff
#print axioms IU1639.NamedGroup.Abelian.root
#print axioms IU1639.NamedGroup.Abelian.Links
#print axioms IU1639.NamedGroup.Abelian.Used
#print axioms IU1639.NamedGroup.Abelian.Used.mono
#print axioms IU1639.NamedGroup.Abelian.Good
#print axioms IU1639.NamedGroup.Abelian.Good.pow
#print axioms IU1639.NamedGroup.Abelian.Good.zpow
#print axioms IU1639.NamedGroup.Abelian.shift
#print axioms IU1639.NamedGroup.Abelian.Good.same
#print axioms IU1639.NamedGroup.Abelian.Hits
#print axioms IU1639.NamedGroup.Abelian.local_order
#print axioms IU1639.NamedGroup.Abelian.Fresh
#print axioms IU1639.NamedGroup.Abelian.choose_image
#print axioms IU1639.NamedGroup.con
#print axioms IU1639.NamedGroup.project_eq
#print axioms IU1639.NamedGroup.project_triple
#print axioms IU1639.NamedGroup.project_models
#print axioms IU1639.NamedGroup.separates
#print axioms IU1639.NamedGroup.cube_laws
#print axioms IU1639.NamedGroup.checked
#print axioms IU1639.NamedGroup.checked_models
#print axioms IU1639.NamedGroup.active_cover
#print axioms IU1639.NamedGroup.Fiber
#print axioms IU1639.NamedGroup.Fiber.Point
#print axioms IU1639.NamedGroup.Fiber.Point.only
#print axioms IU1639.NamedGroup.Fiber.Point.decide
#print axioms IU1639.NamedGroup.Fiber.Point.ext
#print axioms IU1639.NamedGroup.Fiber.select
#print axioms IU1639.NamedGroup.Fiber.label
#print axioms IU1639.NamedGroup.Fiber.support
#print axioms IU1639.NamedGroup.Fiber.assoc
#print axioms IU1639.NamedGroup.Fiber.unitAt
#print axioms IU1639.NamedGroup.Fiber.hasUnit
#print axioms IU1639.NamedGroup.Fiber.unit_spec
#print axioms IU1639.NamedGroup.Fiber.unit
#print axioms IU1639.NamedGroup.Fiber.hasMul
#print axioms IU1639.NamedGroup.Fiber.product
#print axioms IU1639.NamedGroup.Fiber.evaluate
#print axioms IU1639.NamedGroup.Abelian.maximal_links
#print axioms IU1639.NamedGroup.Abelian.total_links
#print axioms IU1639.NamedGroup.Abelian.Target
#print axioms IU1639.NamedGroup.Abelian.Good.killed
#print axioms IU1639.NamedGroup.Abelian.sends
#print axioms IU1639.NamedGroup.Abelian.relation
#print axioms IU1639.NamedGroup.Abelian.split_rel
#print axioms IU1639.NamedGroup.Abelian.total_rel
#print axioms IU1639.NamedGroup.signed_preparation
#print axioms IU1639.NamedGroup.ReceivesSections
#print axioms IU1639.NamedGroup.bounded_sections
#print axioms IU1639.NamedGroup.Family.restrict
#print axioms IU1639.NamedGroup.nonabelian
#print axioms IU1639.NamedGroup.read_central
#print axioms IU1639.NamedGroup.read_nonabelian
#print axioms IU1639.NamedGroup.named_middle_lower
#print axioms IU1639.NamedGroup.prop_covers
#print axioms IU1639.NamedGroup.ordinary_family
#print axioms IU1639.NamedGroup.ordinary_number
#print axioms IU1639.NamedGroup.Exact
#print axioms IU1639.NamedGroup.exact_of_sharp
#print axioms IU1639.NamedGroup.ordinary_rows
#print axioms IU1639.NamedGroup.Same
#print axioms IU1639.NamedGroup.Same.self
#print axioms IU1639.NamedGroup.Same.inf
#print axioms IU1639.NamedGroup.Same.le
#print axioms IU1639.NamedGroup.Same.flip
#print axioms IU1639.NamedGroup.Same.imp
#print axioms IU1639.NamedGroup.Same.all
#print axioms IU1639.NamedGroup.Same.some
#print axioms IU1639.NamedGroup.Match
#print axioms IU1639.NamedGroup.Match.word
#print axioms IU1639.NamedGroup.Match.group
#print axioms IU1639.NamedGroup.Match.model
#print axioms IU1639.NamedGroup.Match.target
#print axioms IU1639.NamedGroup.splice
#print axioms IU1639.NamedGroup.left_piece
#print axioms IU1639.NamedGroup.right_piece
#print axioms IU1639.NamedGroup.trivial_host
#print axioms IU1639.NamedGroup.central
#print axioms IU1639.NamedGroup.total_arrow
#print axioms IU1639.NamedGroup.mul_arrow
#print axioms IU1639.NamedGroup.inj_arrow
#print axioms IU1639.NamedGroup.det
#print axioms IU1639.NamedGroup.Roster.action
#print axioms IU1639.NamedGroup.Roster.labels
#print axioms IU1639.NamedGroup.Roster.product_image
#print axioms IU1639.NamedGroup.Roster.reflects
#print axioms IU1639.NamedGroup.Roster.central_iff
#print axioms IU1639.NamedGroup.Fiber.extend_label
#print axioms IU1639.NamedGroup.Fiber.produces
#print axioms IU1639.NamedGroup.Fiber.model_iff
#print axioms IU1639.NamedGroup.comm
#print axioms IU1639.NamedGroup.wordTwo
#print axioms IU1639.NamedGroup.eval_two
#print axioms IU1639.NamedGroup.twoCode
#print axioms IU1639.NamedGroup.failsTwo
#print axioms IU1639.NamedGroup.force_two
#print axioms IU1639.NamedGroup.read_two
#print axioms IU1639.NamedGroup.read_failure
#print axioms IU1639.NamedGroup.read_arrow
#print axioms IU1639.NamedGroup.realize_arrow
#print axioms IU1639.NamedGroup.equations
#print axioms IU1639.NamedGroup.code_model
#print axioms IU1639.NamedGroup.equations_encode
#print axioms IU1639.NamedGroup.bit_prop
#print axioms IU1639.NamedGroup.himp_p
#print axioms IU1639.NamedGroup.read_group
#print axioms IU1639.NamedGroup.code_group
#print axioms IU1639.NamedGroup.realize
#print axioms IU1639.NamedGroup.Roster.word
#print axioms IU1639.NamedGroup.Roster.model
#print axioms IU1639.NamedGroup.split_join
#print axioms IU1639.NamedGroup.over
#print axioms IU1639.NamedGroup.down
#print axioms IU1639.NamedGroup.same_bit
#print axioms IU1639.NamedGroup.split_bit
#print axioms IU1639.NamedGroup.Roster
#print axioms IU1639.NamedGroup.Roster.make
#print axioms IU1639.NamedGroup.Roster.live
#print axioms IU1639.NamedGroup.Roster.atLabel
#print axioms IU1639.NamedGroup.Roster.A
#print axioms IU1639.NamedGroup.Roster.cover
#print axioms IU1639.NamedGroup.Roster.separate
#print axioms IU1639.NamedGroup.Roster.step
#print axioms IU1639.NamedGroup.Roster.mul
#print axioms IU1639.NamedGroup.Roster.refl
#print axioms IU1639.NamedGroup.Roster.back
#print axioms IU1639.NamedGroup.Roster.point
#print axioms IU1639.NamedGroup.Roster.choose_label
#print axioms IU1639.NamedGroup.Roster.product
#print axioms IU1639.NamedGroup.Roster.canonical
#print axioms IU1639.NamedGroup.Roster.typed
#print axioms IU1639.NamedGroup.Roster.group
#print axioms IU1639.NamedGroup.Fiber.hasInv
#print axioms IU1639.NamedGroup.Fiber.equal
#print axioms IU1639.NamedGroup.Fiber.transports
#print axioms IU1639.NamedGroup.Fiber.symmetric
#print axioms IU1639.NamedGroup.Fiber.identical
#print axioms IU1639.NamedGroup.Fiber.mult
#print axioms IU1639.NamedGroup.Fiber.congruence
#print axioms IU1639.NamedGroup.Fiber.read_inv
#print axioms IU1639.NamedGroup.Fiber.eq_iff
#print axioms IU1639.NamedGroup.Fiber.decided_iff
#print axioms IU1639.NamedGroup.Fiber.two
#print axioms IU1639.NamedGroup.Fiber.commutes
#print axioms IU1639.NamedGroup.Fiber.bounded
#print axioms IU1639.NamedGroup.active_sections
#print axioms IU1639.NamedGroup.StablePair
#print axioms IU1639.NamedGroup.StablePair.restrict
#print axioms IU1639.NamedGroup.stage_sections
#print axioms IU1639.NamedGroup.abelian_sections
#print axioms IU1639.NamedGroup.Fiber.read_one
#print axioms IU1639.NamedGroup.Fiber.ev
#print axioms IU1639.NamedGroup.Fiber.tuples
#print axioms IU1639.NamedGroup.Fiber.models
#print axioms IU1639.NamedGroup.Fiber.commute
#print axioms IU1639.NamedGroup.Fiber.name
#print axioms IU1639.NamedGroup.Fiber.name_injective
#print axioms IU1639.NamedGroup.extendIndex
#print axioms IU1639.NamedGroup.extendIndex_range
#print axioms IU1639.NamedGroup.Fiber.cut
#print axioms IU1639.NamedGroup.Fiber.cut_size
#print axioms IU1639.NamedGroup.Fiber.cut_map
#print axioms IU1639.NamedGroup.Detects
#print axioms IU1639.NamedGroup.compress
#print axioms IU1639.NamedGroup.GCH
#print axioms IU1639.NamedGroup.locked
#print axioms IU1639.NamedGroup.one_host
#print axioms IU1639.NamedGroup.stage_order
#print axioms IU1639.NamedGroup.eventual_graphs
#print axioms IU1639.NamedGroup.Fiber.mk
#print axioms IU1639.NamedGroup.Fiber.Point.mk
#print axioms IU1639.NamedGroup.Fiber.Point.val
#print axioms IU1639.NamedGroup.Fiber.Point.single
#print axioms IU1639.NamedGroup.Fiber.Point.typed
#print axioms IU1639.NamedGroup.Fiber.Point.small
#print axioms IU1639.NamedGroup.Fiber.Point.cover
#print axioms IU1639.NamedGroup.Roster.mk
#print axioms IU1639.NamedGroup.Roster.D
#print axioms IU1639.NamedGroup.Roster.l
#print axioms IU1639.NamedGroup.Roster.onto
#print axioms IU1639.NamedGroup.Fiber.instGroupPoint_sectionGroup1639
#print axioms IU1639.NamedGroup.Fiber.instOnePoint
#print axioms IU1639.NamedGroup.Fiber.instMulPoint

open Lean in
run_cmd do
  let env ← getEnv
  let base := `IU1639.NamedGroup
  let paths : List (Name × List Name) := [
    (base ++ `signed_preparation, [`IU1635.uni_locked_block_complete, `IU1635.clean_pair_lemma]),
    (base ++ `in_realization, [`IU1639.all_varieties, `IU1639.rows, base ++ `ordinary_family,
      base ++ `read_nonabelian, base ++ `read_failure, base ++ `realize, base ++ `realize_arrow]),
    (base ++ `cohen_comparisons, [`IU1639.cohen_step, `IU1638.cohen, `IU1631.exactTransfer,
      base ++ `Comparisons.sets, base ++ `Wleast_of_local, base ++ `Wlower_of_local,
      base ++ `Wfamily_iff, base ++ `Wmake, base ++ `Wextract, base ++ `Wlists,
      `IU1632.Raw.enumerate, `IU1631.range_small,
      base ++ `exact_first, base ++ `Abelian.global_host, base ++ `Abelian.local_host,
      base ++ `Abelian.embed, base ++ `Abelian.total_links, base ++ `Abelian.maximal_links,
      base ++ `Abelian.extend, base ++ `Abelian.choose_image, base ++ `Abelian.local_order,
      base ++ `Abelian.root, `IU.Root.Ch17.JointGroups.rationalOrderTag_order,
      base ++ `cohen_upper, base ++ `named_middle_lower, base ++ `named_last_lower,
      base ++ `detected_repeated, base ++ `detected_exceptional, base ++ `compress,
      base ++ `Fiber.models, base ++ `Roster.image, base ++ `small_family_two,
      `IU.Root.Ch17.JointGroups.Boundary.lower_from_patterns,
      `IU.Root.Ch17.JointGroups.Boundary.GroupThree.transfer]),
    (base ++ `bounded_sections, [base ++ `eventual_graphs, base ++ `stage_sections,
      `IU1639.stage_ground_host, `IU1639.stable_exponents, `IU1631.exactTransfer]),
    (base ++ `abelian_sections, [`IU.Root.Ch17.JointGroups.Boundary.GroupHost.abelian,
      base ++ `Fiber.commutes, `IU1639.stable_exponents]),
    (base ++ `Fiber.arrow_iff,[base ++ `Fiber.realize_map,base ++ `Fiber.lift_map])]
  for (root, targets) in paths do
    let mut seen : NameSet := {}
    let mut work := [root]
    for _ in [:150000] do
      let n :: ns := work | break
      work := ns
      if seen.contains n then continue
      seen := seen.insert n
      if (`IU1639).isPrefixOf n || n == `IU1635.uni_locked_block_complete then
        let some d := env.find? n | throwError "missing {n}"
        for c in d.getUsedConstantsAsSet do
          work := c :: work
    unless work.isEmpty do throwError "traversal did not finish for {root}"
    for t in targets do
      unless seen.contains t do throwError "unreachable {t} from {root}"
      logInfo m!"{root} uses {t}"
