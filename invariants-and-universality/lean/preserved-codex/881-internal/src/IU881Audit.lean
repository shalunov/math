import IU881Reduction
open IU823FO IU881
universe u

#check (IU881.Printed : Model.{u} → Prop)
#check (IU881.counterexample_reduction :
  ∀ M : Model.{u}, ¬ IU881.Printed M →
    AD M ∧ ¬ Fair M (fun _ => False) ∧
      (BadMatching M ∨ BadSections M ∨ BadSlice M))

#print IU881.Printed
#print IU881.cancellation
#print IU881.rigidity
#print IU881.RK
#print IU881.outer
#print IU881.coins
#print IU881.martin
#print IU881.Fair
#print IU881.budget
#print IU881.unmatched
#print IU881.failedLift
#print IU881.BadMatching
#print IU881.BadSections
#print IU881.BadSlice
#check IU881.tensor
#check IU881.retain_outer
#check IU881.leading_dominates
#check IU881.exclude_leader_only
#check IU881.no_conditional_constant
#check IU881.rigidity_dominating
#check IU881.rigidity_failure
#check IU881.diagonal_comparison
#check IU881.high_stable_failure
#check IU881.martin_fails
#check IU881.commutes.push
#check IU881.matching_failure
#check IU881.counterexample_reduction

#print axioms IU881.cut
#print axioms IU881.graphOn
#print axioms IU881.Maps
#print axioms IU881.cross
#print axioms IU881.arrows
#print axioms IU881.degrees
#print axioms IU881.lists
#print axioms IU881.vectors
#print axioms IU881.extendsWord
#print axioms IU881.hit
#print axioms IU881.seen
#print axioms IU881.budget
#print axioms IU881.Fair
#print axioms IU881.row
#print axioms IU881.vector
#print axioms IU881.cones
#print axioms IU881.martin
#print axioms IU881.coins
#print axioms IU881.outer
#print axioms IU881.ultra
#print axioms IU881.pull
#print axioms IU881.RK
#print axioms IU881.cancellation
#print axioms IU881.rigidity
#print axioms IU881.Printed
#print axioms IU881.mem_cut
#print axioms IU881.mem_graph
#print axioms IU881.rd_graph
#print axioms IU881.maps_graph
#print axioms IU881.maps_ext
#print axioms IU881.dsub
#print axioms IU881.vpow
#print axioms IU881.vcut
#print axioms IU881.vgraph
#print axioms IU881.allR
#print axioms IU881.mem_cross
#print axioms IU881.in_cross
#print axioms IU881.mem_vectors
#print axioms IU881.in_degrees
#print axioms IU881.mem_degrees
#print axioms IU881.mem_pull
#print axioms IU881.pull_sub
#print axioms IU881.rowV
#print axioms IU881.row_spec
#print axioms IU881.bitV
#print axioms IU881.joinV
#print axioms IU881.vectorV
#print axioms IU881.vector_maps
#print axioms IU881.vector_in
#print axioms IU881.vector_get
#print axioms IU881.extendsD
#print axioms IU881.hitD
#print axioms IU881.seenD
#print axioms IU881.budgetD
#print axioms IU881.fairD
#print axioms IU881.conesD
#print axioms IU881.martinD
#print axioms IU881.coinsD
#print axioms IU881.outerD
#print axioms IU881.mem_martin
#print axioms IU881.mem_coins
#print axioms IU881.mem_outer
#print axioms IU881.first
#print axioms IU881.second
#print axioms IU881.firstV
#print axioms IU881.secondV
#print axioms IU881.Fair.mono
#print axioms IU881.fair_congr
#print axioms IU881.cone_congr
#print axioms IU881.cone_const
#print axioms IU881.fiber
#print axioms IU881.fiberV
#print axioms IU881.mem_fiber
#print axioms IU881.fiber_sub
#print axioms IU881.fullRows
#print axioms IU881.mem_fullRows
#print axioms IU881.coins_fiber
#print axioms IU881.tensor
#print axioms IU881.keepFirst
#print axioms IU881.keep_maps
#print axioms IU881.keep_read
#print axioms IU881.retain_outer
#print axioms IU881.empty_vector
#print axioms IU881.tag
#print axioms IU881.tag_mem
#print axioms IU881.tag_sub
#print axioms IU881.lift_sub
#print axioms IU881.tag_ne
#print axioms IU881.tag_inj
#print axioms IU881.seen_next
#print axioms IU881.seen_bottom
#print axioms IU881.cup
#print axioms IU881.cup_mem
#print axioms IU881.seen_cases
#print axioms IU881.budget_union
#print axioms IU881.Fair.inter
#print axioms IU881.fair_true
#print axioms IU881.below
#print axioms IU881.belowD
#print axioms IU881.below_deg
#print axioms IU881.below_refl
#print axioms IU881.below_trans
#print axioms IU881.below_join
#print axioms IU881.coneAt
#print axioms IU881.mem_coneAt
#print axioms IU881.coneAt_full
#print axioms IU881.output
#print axioms IU881.source
#print axioms IU881.dominates
#print axioms IU881.lowerIdeal
#print axioms IU881.lowerD
#print axioms IU881.lowerV
#print axioms IU881.lower_mem
#print axioms IU881.lower_field
#print axioms IU881.zeroTape
#print axioms IU881.zero_le
#print axioms IU881.leading_dominates
#print axioms IU881.RunsAt
#print axioms IU881.runsAtD
#print axioms IU881.downReal
#print axioms IU881.downV
#print axioms IU881.down_surj
#print axioms IU881.challenge
#print axioms IU881.challenge_game
#print axioms IU881.replyAt
#print axioms IU881.replyV
#print axioms IU881.choose_degrees
#print axioms IU881.below_list
#print axioms IU881.Slots.nat_sub
#print axioms IU881.Slots.nat_covered
#print axioms IU881.Slots.slot
#print axioms IU881.Slots.slot_inj
#print axioms IU881.Slots.slot_mono
#print axioms IU881.Slots.slot_high
#print axioms IU881.Slots.matched
#print axioms IU881.Slots.matchedD
#print axioms IU881.Slots.cover
#print axioms IU881.Slots.cover_mem
#print axioms IU881.Slots.cover_hits
#print axioms IU881.Slots.seen_match
#print axioms IU881.Slots.witnessAt
#print axioms IU881.Slots.witness_spec
#print axioms IU881.Slots.witnessV
#print axioms IU881.Slots.liveBit
#print axioms IU881.Slots.at_slot
#print axioms IU881.Slots.at_data
#print axioms IU881.Slots.at_marker
#print axioms IU881.Slots.pack
#print axioms IU881.Slots.liveD
#print axioms IU881.Slots.packV
#print axioms IU881.Slots.pack_mem
#print axioms IU881.Slots.pack_read
#print axioms IU881.Slots.pack_le
#print axioms IU881.Slots.unpack_bit
#print axioms IU881.Slots.pack_inj
#print axioms IU881.Slots.cover_budget
#print axioms IU881.Slots.avoid_list
#print axioms IU881.avoids
#print axioms IU881.allowed
#print axioms IU881.mem_allowed
#print axioms IU881.allowed_sub
#print axioms IU881.avoid_section
#print axioms IU881.allowed_full
#print axioms IU881.front
#print axioms IU881.front_maps
#print axioms IU881.front_read
#print axioms IU881.strip
#print axioms IU881.mem_strip
#print axioms IU881.strip_sub
#print axioms IU881.strip_law
#print axioms IU881.front_law
#print axioms IU881.leading_of_reduction
#print axioms IU881.cones_inter
#print axioms IU881.exclude_leader_only
#print axioms IU881.row_le
#print axioms IU881.avoid_lower
#print axioms IU881.co
#print axioms IU881.mem_co
#print axioms IU881.co_sub
#print axioms IU881.pull_co
#print axioms IU881.pull_push
#print axioms IU881.commEvent
#print axioms IU881.inside_commEvent
#print axioms IU881.commutes
#print axioms IU881.reindex
#print axioms IU881.reindex_mem
#print axioms IU881.reindex_at
#print axioms IU881.reindex_fiber
#print axioms IU881.commutes.push
#print axioms IU881.compare
#print axioms IU881.compare_mem
#print axioms IU881.compare_at
#print axioms IU881.compare_full
#print axioms IU881.martin_fails
#print axioms IU881.no_false_from_U
#print axioms IU881.martin_decides_from_U
#print axioms IU881.escape_set
#print axioms IU881.escape
#print axioms IU881.composite_dominates
#print axioms IU881.conflict
#print axioms IU881.conflictD
#print axioms IU881.conflict_cone
#print axioms IU881.rigidity_dominating
#print axioms IU881.tapes
#print axioms IU881.twoTapes
#print axioms IU881.conflictTest
#print axioms IU881.mem_conflictTest
#print axioms IU881.conflict_iff
#print axioms IU881.freeze
#print axioms IU881.freeze_maps
#print axioms IU881.freeze_read
#print axioms IU881.BadSections
#print axioms IU881.BadSlice
#print axioms IU881.bad_slice_of_vertical
#print axioms IU881.rigidity_failure
#print axioms IU881.coord
#print axioms IU881.fixedAt
#print axioms IU881.constantAt
#print axioms IU881.fixedD
#print axioms IU881.constantV
#print axioms IU881.constant_in
#print axioms IU881.constant_spec
#print axioms IU881.coord_in
#print axioms IU881.no_conditional_constant
#print axioms IU881.inner_if_bad_coin
#print axioms IU881.empty_target
#print axioms IU881.empty_source
#print axioms IU881.observes
#print axioms IU881.sameOnRow
#print axioms IU881.stableAt
#print axioms IU881.sameD
#print axioms IU881.diagonal_comparison
#print axioms IU881.stable_rows
#print axioms IU881.integrated
#print axioms IU881.integrated_mem
#print axioms IU881.integrated_at
#print axioms IU881.high_stable_failure
#print axioms IU881.hasMatching
#print axioms IU881.unmatched
#print axioms IU881.failedLift
#print axioms IU881.BadMatching
#print axioms IU881.matching_failure
#print axioms IU881.counterexample_reduction
