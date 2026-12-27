import SignedThreeLevels1639
import Lean.Util.FoldConsts
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option pp.universes true
#check @IU1639.NamedGroup.Successive.three_levels
#check @IU1639.NamedGroup.Successive.product_truth
#check @IU1639.NamedGroup.Successive.last_lower
#check @IU1639.NamedGroup.Successive.middle_lower
#check @IU1639.NamedGroup.Successive.host_list
#check @IU1639.NamedGroup.Successive.stage_host
#check @IU1639.NamedGroup.Successive.receive
#check @IU1639.NamedGroup.Successive.local_lifts
#check @IU1639.NamedGroup.Successive.named_hosts
#check @IU1639.NamedGroup.Successive.binary_truth
#check @IU1639.NamedGroup.Successive.product_powers
#check @IU1639.NamedGroup.Successive.product_preserves
#check @IU1639.NamedGroup.Successive.product_ladders
#print IU1639.NamedGroup.Successive.K
#print IU1639.NamedGroup.Successive.Theta
#print IU1639.NamedGroup.Successive.Delta
#print IU1639.NamedGroup.Successive.Gates
#print IU1639.NamedGroup.Successive.Columns
#print IU1639.NamedGroup.Successive.All
#print IU1639.NamedGroup.Successive.First
#print IU1639.NamedGroup.Successive.Stages
#print IU1639.NamedGroup.Successive.Calculation
#print IU1639.NamedGroup.Successive.NamedHosts
#print IU1639.NamedGroup.Successive.ListOfHosts
#print IU1639.NamedGroup.Successive.BinaryTruth
#print IU1639.NamedGroup.Middle.ThreeTruth
#print IU1639.NamedGroup.Middle.Prices
#print IU1639.NamedGroup.Middle.Attained
#print IU1639.NamedGroup.Family
#print IU1639.NamedGroup.WleastGroups
#print IU1639.NamedGroup.nonabelian
#print IU1639.NamedGroup.failsTwo
#print axioms IU1639.NamedGroup.Successive.BinaryTruth
#print axioms IU1639.NamedGroup.Successive.binary_truth
#print axioms IU1639.NamedGroup.Successive.rep_guest
#print axioms IU1639.NamedGroup.Successive.exc_guest
#print axioms IU1639.NamedGroup.Successive.must_be_two
#print axioms IU1639.NamedGroup.Successive.last_lower
#print axioms IU1639.NamedGroup.Successive.Delta
#print axioms IU1639.NamedGroup.Successive.Separated
#print axioms IU1639.NamedGroup.Successive.separated_mapped
#print axioms IU1639.NamedGroup.Successive.signed_branches
#print axioms IU1639.NamedGroup.Successive.delta_lt
#print axioms IU1639.NamedGroup.Successive.pattern_count
#print axioms IU1639.NamedGroup.Successive.Branch
#print axioms IU1639.NamedGroup.Successive.Possible
#print axioms IU1639.NamedGroup.Successive.possible
#print axioms IU1639.NamedGroup.Successive.Possible.mono
#print axioms IU1639.NamedGroup.Successive.Possible.read
#print axioms IU1639.NamedGroup.Successive.hold
#print axioms IU1639.NamedGroup.Successive.hold_intro
#print axioms IU1639.NamedGroup.Successive.hold_elim
#print axioms IU1639.NamedGroup.Successive.hold_pair
#print axioms IU1639.NamedGroup.Successive.blend
#print axioms IU1639.NamedGroup.Successive.blend_laws
#print axioms IU1639.NamedGroup.Successive.Cloud
#print axioms IU1639.NamedGroup.Successive.cloud_yes
#print axioms IU1639.NamedGroup.Successive.cloud_no
#print axioms IU1639.NamedGroup.Successive.branch_table
#print axioms IU1639.NamedGroup.Successive.Ccc
#print axioms IU1639.NamedGroup.Successive.freeze
#print axioms IU1639.NamedGroup.Successive.slice_below
#print axioms IU1639.NamedGroup.Successive.local_read
#print axioms IU1639.NamedGroup.Successive.refine_sup
#print axioms IU1639.NamedGroup.Successive.glue
#print axioms IU1639.NamedGroup.Successive.mix_index
#print axioms IU1639.NamedGroup.Successive.extend_dense
#print axioms IU1639.NamedGroup.Successive.expand
#print axioms IU1639.NamedGroup.Successive.topTag
#print axioms IU1639.NamedGroup.Successive.roof
#print axioms IU1639.NamedGroup.Successive.zone
#print axioms IU1639.NamedGroup.Successive.sign
#print axioms IU1639.NamedGroup.Successive.Pattern
#print axioms IU1639.NamedGroup.Successive.Pattern.mk
#print axioms IU1639.NamedGroup.Successive.Pattern.pair
#print axioms IU1639.NamedGroup.Successive.Pattern.excludes
#print axioms IU1639.NamedGroup.Successive.hop
#print axioms IU1639.NamedGroup.Successive.conflict
#print axioms IU1639.NamedGroup.Successive.same_branch
#print axioms IU1639.NamedGroup.Successive.power_eq
#print axioms IU1639.NamedGroup.Successive.matrix
#print axioms IU1639.NamedGroup.Successive.corrected
#print axioms IU1639.NamedGroup.Successive.Net
#print axioms IU1639.NamedGroup.Successive.net_of_family
#print axioms IU1639.NamedGroup.Successive.net_points
#print axioms IU1639.NamedGroup.Successive.net_roster
#print axioms IU1639.NamedGroup.Successive.thin_index
#print axioms IU1639.NamedGroup.Successive.net_subgroup
#print axioms IU1639.NamedGroup.Successive.small_closure
#print axioms IU1639.NamedGroup.Successive.Tag
#print axioms IU1639.NamedGroup.Successive.Choice
#print axioms IU1639.NamedGroup.Successive.squareIndex
#print axioms IU1639.NamedGroup.Successive.ColorDecoder
#print axioms IU1639.NamedGroup.Successive.center_decoder
#print axioms IU1639.NamedGroup.Successive.LocalHandles
#print axioms IU1639.NamedGroup.Successive.add_zero_iff
#print axioms IU1639.NamedGroup.Successive.form_exists
#print axioms IU1639.NamedGroup.Successive.Rung
#print axioms IU1639.NamedGroup.Successive.Ladder
#print axioms IU1639.NamedGroup.Successive.Test
#print axioms IU1639.NamedGroup.Successive.Test.mk
#print axioms IU1639.NamedGroup.Successive.Test.eq
#print axioms IU1639.NamedGroup.Successive.Test.v
#print axioms IU1639.NamedGroup.Successive.Test.net
#print axioms IU1639.NamedGroup.Successive.Test.sym
#print axioms IU1639.NamedGroup.Successive.Test.trans
#print axioms IU1639.NamedGroup.Successive.Test.phi
#print axioms IU1639.NamedGroup.Successive.Test.changeL
#print axioms IU1639.NamedGroup.Successive.Test.changeR
#print axioms IU1639.NamedGroup.Successive.Under
#print axioms IU1639.NamedGroup.Successive.join_bounds
#print axioms IU1639.NamedGroup.Successive.Test.Closed
#print axioms IU1639.NamedGroup.Successive.Test.reflected
#print axioms IU1639.NamedGroup.Successive.Test.Seal
#print axioms IU1639.NamedGroup.Successive.Test.sealing
#print axioms IU1639.NamedGroup.Successive.OpenMap
#print axioms IU1639.NamedGroup.Successive.OpenMap.mk
#print axioms IU1639.NamedGroup.Successive.OpenMap.f
#print axioms IU1639.NamedGroup.Successive.OpenMap.mono
#print axioms IU1639.NamedGroup.Successive.OpenMap.lift
#print axioms IU1639.NamedGroup.Successive.OpenMap.pre
#print axioms IU1639.NamedGroup.Successive.OpenMap.ro
#print axioms IU1639.NamedGroup.Successive.OpenMap.mem
#print axioms IU1639.NamedGroup.Successive.OpenMap.sup
#print axioms IU1639.NamedGroup.Successive.OpenMap.inf
#print axioms IU1639.NamedGroup.Successive.OpenMap.hom
#print axioms IU1639.NamedGroup.Successive.OpenMap.hit
#print axioms IU1639.NamedGroup.Successive.OpenMap.inj
#print axioms IU1639.NamedGroup.Successive.left
#print axioms IU1639.NamedGroup.Successive.right
#print axioms IU1639.NamedGroup.Successive.fstB
#print axioms IU1639.NamedGroup.Successive.sndB
#print axioms IU1639.NamedGroup.Successive.rectangle
#print axioms IU1639.NamedGroup.Successive.Examples
#print axioms IU1639.NamedGroup.Successive.Examples.mk
#print axioms IU1639.NamedGroup.Successive.Examples.G
#print axioms IU1639.NamedGroup.Successive.Examples.inst
#print axioms IU1639.NamedGroup.Successive.Examples.D
#print axioms IU1639.NamedGroup.Successive.Examples.models
#print axioms IU1639.NamedGroup.Successive.Examples.tuple
#print axioms IU1639.NamedGroup.Successive.Examples.Y
#print axioms IU1639.NamedGroup.Successive.Examples.group
#print axioms IU1639.NamedGroup.Successive.Examples.eval
#print axioms IU1639.NamedGroup.Successive.Examples.exactEq
#print axioms IU1639.NamedGroup.Successive.Examples.realizes
#print axioms IU1639.NamedGroup.Successive.Guest
#print axioms IU1639.NamedGroup.Successive.pattern_intro
#print axioms IU1639.NamedGroup.Successive.host_pattern
#print axioms IU1639.NamedGroup.Successive.boundary_count
#print axioms IU1639.NamedGroup.Successive.Passage
#print axioms IU1639.NamedGroup.Successive.Passage.mk
#print axioms IU1639.NamedGroup.Successive.Passage.yes
#print axioms IU1639.NamedGroup.Successive.Passage.no
#print axioms IU1639.NamedGroup.Successive.System
#print axioms IU1639.NamedGroup.Successive.System.mk
#print axioms IU1639.NamedGroup.Successive.System.phi
#print axioms IU1639.NamedGroup.Successive.System.psi
#print axioms IU1639.NamedGroup.Successive.System.exclude
#print axioms IU1639.NamedGroup.Successive.System.pair
#print axioms IU1639.NamedGroup.Successive.System.triple
#print axioms IU1639.NamedGroup.Successive.repeated
#print axioms IU1639.NamedGroup.Successive.exceptional
#print axioms IU1639.NamedGroup.Successive.valid
#print axioms IU1639.NamedGroup.Successive.evt
#print axioms IU1639.NamedGroup.Successive.eqT
#print axioms IU1639.NamedGroup.Successive.proj_tuple
#print axioms IU1639.NamedGroup.Successive.evt_intro
#print axioms IU1639.NamedGroup.Successive.evt_part
#print axioms IU1639.NamedGroup.Successive.host_test
#print axioms IU1639.NamedGroup.Successive.axisMap
#print axioms IU1639.NamedGroup.Successive.axis_agrees
#print axioms IU1639.NamedGroup.Successive.axis_central
#print axioms IU1639.NamedGroup.Successive.local_lifts
#print axioms IU1639.NamedGroup.Successive.pt_exact
#print axioms IU1639.NamedGroup.Successive.pt_central
#print axioms IU1639.NamedGroup.Successive.match_pieces
#print axioms IU1639.NamedGroup.Successive.tail_rows
#print axioms IU1639.NamedGroup.Successive.fresh_bit
#print axioms IU1639.NamedGroup.Successive.impossible
#print axioms IU1639.NamedGroup.Successive.binary_budget
#print axioms IU1639.NamedGroup.Successive.count_cc
#print axioms IU1639.NamedGroup.Successive.Thin
#print axioms IU1639.NamedGroup.Successive.thin_of_cc
#print axioms IU1639.NamedGroup.Successive.count_theta
#print axioms IU1639.NamedGroup.Successive.Columns
#print axioms IU1639.NamedGroup.Successive.Short
#print axioms IU1639.NamedGroup.Successive.All
#print axioms IU1639.NamedGroup.Successive.Cut
#print axioms IU1639.NamedGroup.Successive.short_chain
#print axioms IU1639.NamedGroup.Successive.Resources
#print axioms IU1639.NamedGroup.Successive.Resources.mk
#print axioms IU1639.NamedGroup.Successive.Resources.thin
#print axioms IU1639.NamedGroup.Successive.Resources.count
#print axioms IU1639.NamedGroup.Successive.Resources.streams
#print axioms IU1639.NamedGroup.Successive.Resources.square
#print axioms IU1639.NamedGroup.Successive.resources
#print axioms IU1639.NamedGroup.Successive.Reflects
#print axioms IU1639.NamedGroup.Successive.closed_bound
#print axioms IU1639.NamedGroup.Successive.product_reflects
#print axioms IU1639.NamedGroup.Successive.named_guess
#print axioms IU1639.NamedGroup.Successive.product_ladders
#print axioms IU1639.NamedGroup.Successive.middle_lower
#print axioms IU1639.NamedGroup.Successive.succK_lt
#print axioms IU1639.NamedGroup.Successive.full_size
#print axioms IU1639.NamedGroup.Successive.large_names
#print axioms IU1639.NamedGroup.Successive.last_upper
#print axioms IU1639.NamedGroup.Successive.same_asSet
#print axioms IU1639.NamedGroup.Successive.Lists
#print axioms IU1639.NamedGroup.Successive.of_count
#print axioms IU1639.NamedGroup.Successive.power_exact
#print axioms IU1639.NamedGroup.Successive.basic_below
#print axioms IU1639.NamedGroup.Successive.freeze_sequence
#print axioms IU1639.NamedGroup.Successive.clear_column
#print axioms IU1639.NamedGroup.Successive.probe
#print axioms IU1639.NamedGroup.Successive.flip_probe
#print axioms IU1639.NamedGroup.Successive.bound_index
#print axioms IU1639.NamedGroup.Successive.protect_product
#print axioms IU1639.NamedGroup.Successive.first_protection
#print axioms IU1639.NamedGroup.Successive.product_preserves
#print axioms IU1639.NamedGroup.Successive.column_names
#print axioms IU1639.NamedGroup.Successive.list_reals
#print axioms IU1639.NamedGroup.Successive.product_powers
#print axioms IU1639.NamedGroup.Successive.imageIndex
#print axioms IU1639.NamedGroup.Successive.split_at
#print axioms IU1639.NamedGroup.Successive.reverse_index
#print axioms IU1639.NamedGroup.Successive.encode
#print axioms IU1639.NamedGroup.Successive.square_product
#print axioms IU1639.NamedGroup.Successive.Streams
#print axioms IU1639.NamedGroup.Successive.streams_product
#print axioms IU1639.NamedGroup.Successive.comparisons
#print axioms IU1639.NamedGroup.Successive.product_truth
#print axioms IU1639.NamedGroup.Successive.subfiber
#print axioms IU1639.NamedGroup.Successive.pad
#print axioms IU1639.NamedGroup.Successive.Accept
#print axioms IU1639.NamedGroup.Successive.accepts
#print axioms IU1639.NamedGroup.Successive.K
#print axioms IU1639.NamedGroup.Successive.Theta
#print axioms IU1639.NamedGroup.Successive.Gates
#print axioms IU1639.NamedGroup.Successive.parameters
#print axioms IU1639.NamedGroup.Successive.First
#print axioms IU1639.NamedGroup.Successive.First.mk
#print axioms IU1639.NamedGroup.Successive.First.live
#print axioms IU1639.NamedGroup.Successive.First.signed
#print axioms IU1639.NamedGroup.Successive.First.size
#print axioms IU1639.NamedGroup.Successive.First.closed
#print axioms IU1639.NamedGroup.Successive.First.cc
#print axioms IU1639.NamedGroup.Successive.First.universal
#print axioms IU1639.NamedGroup.Successive.First.powers
#print axioms IU1639.NamedGroup.Successive.First.guesses
#print axioms IU1639.NamedGroup.Successive.First.fusion
#print axioms IU1639.NamedGroup.Successive.First.bound
#print axioms IU1639.NamedGroup.Successive.First.chain
#print axioms IU1639.NamedGroup.Successive.First.painted
#print axioms IU1639.NamedGroup.Successive.signed_first
#print axioms IU1639.NamedGroup.Successive.closedAt
#print axioms IU1639.NamedGroup.Successive.step_closure
#print axioms IU1639.NamedGroup.Successive.above_closure
#print axioms IU1639.NamedGroup.Successive.closure_club
#print axioms IU1639.NamedGroup.Successive.guess_closure
#print axioms IU1639.NamedGroup.Successive.restrictMap
#print axioms IU1639.NamedGroup.Successive.cutHom
#print axioms IU1639.NamedGroup.Successive.cut_injective
#print axioms IU1639.NamedGroup.Successive.cut_principal
#print axioms IU1639.NamedGroup.Successive.cut_bit
#print axioms IU1639.NamedGroup.Successive.cut_array
#print axioms IU1639.NamedGroup.Successive.cut_table
#print axioms IU1639.NamedGroup.Successive.truncatePoint
#print axioms IU1639.NamedGroup.Successive.truncate_eq
#print axioms IU1639.NamedGroup.Successive.truncateHom
#print axioms IU1639.NamedGroup.Successive.compress_arrow
#print axioms IU1639.NamedGroup.Successive.sub_bounds
#print axioms IU1639.NamedGroup.Successive.stage_witness
#print axioms IU1639.NamedGroup.Successive.stage_host
#print axioms IU1639.NamedGroup.Successive.net_pair
#print axioms IU1639.NamedGroup.Successive.center_map
#print axioms IU1639.NamedGroup.Successive.receive_large
#print axioms IU1639.NamedGroup.Successive.receive
#print axioms IU1639.NamedGroup.Successive.Stages
#print axioms IU1639.NamedGroup.Successive.stages
#print axioms IU1639.NamedGroup.Successive.NamedHosts
#print axioms IU1639.NamedGroup.Successive.named_hosts
#print axioms IU1639.NamedGroup.Successive.Calculation
#print axioms IU1639.NamedGroup.Successive.calculation
#print axioms IU1639.NamedGroup.Successive.three_levels
#print axioms IU1639.NamedGroup.Successive.ListOfHosts
#print axioms IU1639.NamedGroup.Successive.host_list
#print axioms IU1639.NamedGroup.Successive.ListOfHosts.upper
#print axioms IU1639.NamedGroup.Successive.signed_upper
#print axioms IU1639.NamedGroup.Successive.net_sequences
#print axioms IU1639.NamedGroup.Successive.point_size
#print axioms IU1639.NamedGroup.Successive.Core
#print axioms IU1639.NamedGroup.Successive.Core.mk
#print axioms IU1639.NamedGroup.Successive.Core.D
#print axioms IU1639.NamedGroup.Successive.Core.size
#print axioms IU1639.NamedGroup.Successive.Core.net
#print axioms IU1639.NamedGroup.Successive.Core.root
#print axioms IU1639.NamedGroup.Successive.Core.mix
#print axioms IU1639.NamedGroup.Successive.Core.clip
#print axioms IU1639.NamedGroup.Successive.Core.receive
#print axioms IU1639.NamedGroup.Successive.cut_powers
#print axioms IU1639.NamedGroup.Successive.core_exists
#print axioms IU1639.NamedGroup.Successive.colored_bit
#print axioms IU1639.NamedGroup.Successive.stage_bits
#print axioms IU1639.NamedGroup.Successive.bits_no
#print axioms IU1639.NamedGroup.Successive.bit_read
#print axioms IU1639.NamedGroup.Successive.product_bits
#print axioms IU1639.NamedGroup.Successive.thin_fibers
#print axioms IU1639.NamedGroup.Successive.shrink
#print axioms IU1639.NamedGroup.Successive.basis_bound

open Lean in
run_cmd do
  let env ← getEnv
  let base := `IU1639.NamedGroup.Successive
  let root := base ++ `three_levels
  let localNames : List Name := [
    `signed_first, `stages, `calculation, `product_truth, `product_preserves,
    `product_powers, `product_ladders, `binary_truth, `binary_budget, `product_bits,
    `freeze_sequence, `list_reals, `power_exact, `separated_mapped, `product_reflects,
    `comparisons, `middle_lower, `last_lower, `last_upper, `must_be_two,
    `boundary_count, `same_branch, `conflict, `branch_table, `accepts, `rep_guest, `exc_guest,
    `named_hosts, `host_list, `stage_host, `resources, `streams_product, `square_product,
    `local_read, `cut_table, `cut_array, `receive, `receive_large, `core_exists,
    `form_exists, `match_pieces, `local_lifts, `corrected, `matrix, `basis_bound]
  let deps : List Name := [
    `IU1639.NamedGroup.signed_preparation, `IU1639.NamedGroup.exact_first,
    `IU1639.NamedGroup.graph_budget, `IU1639.NamedGroup.Wminimum,
    `IU1639.NamedGroup.Middle.whole_truth, `IU1639.NamedGroup.Middle.attained,
    `IU1639.NamedGroup.Fiber.lift_map, `IU1639.NamedGroup.Fiber.realize_map,
    `IU1631.exactTransfer, `IU1638.WleastTruth_top, `IU.Root.Ch17.JointGroups.formsOnCyclicSums_generator]
  let mut seen : NameSet := {}
  let mut work := [root]
  for _ in [:250000] do
    let n :: ns := work | break
    work := ns
    if seen.contains n then continue
    seen := seen.insert n
    if (`IU1639).isPrefixOf n then
      let some d := env.find? n | throwError "missing {n}"
      for u in d.getUsedConstantsAsSet do
        work := u :: work
  unless work.isEmpty do throwError "unfinished traversal"
  for t in deps ++ localNames.map (base ++ ·) do
    unless seen.contains t do throwError "unreachable {t} from {root}"
    logInfo m!"{root} uses {t}"
