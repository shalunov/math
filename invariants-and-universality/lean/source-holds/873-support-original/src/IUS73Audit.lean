import IUS73Result
/-! Exact input, receiver, checked scope, residual predicate and transitive
axiom reports. No proof of Needed872 or Printed is asserted. -/
universe u
set_option pp.fullNames true
set_option pp.universes true

#print IU873.Needed872
#print IU873.SupportFacts
#print IU873.Supported
#print IU873.Determines
#print IU873.InternallyFinite
#print IU873.rowEvent
#print IU873.ComputesRow
#print IU873.essentials
#print IU873.Unchanged
#print IU873.ImageLaw
#print IU873.Listing.Factors
#print IU873.Printed
#check (IU873.receiver_873 :
  ∀ M : IU823FO.Model.{u}, IU873.Needed872 M → IU873.Printed M)
#check (IU873Support.remaining :
  ∀ M : IU823FO.Model.{u}, IU873.Needed872 M ↔ (IU823FO.AD M → ¬IU873Support.Failure M))
#check IU873Support.finite_support
#check IU873Support.row_iff
#check IU873Support.failure_of_missing_jump
#print IU873Support.Agreement
#print IU873Support.computed
#print IU873Support.hits
#print IU873Support.Full
#print IU873Support.EqualOn
#print IU873Support.mask
#print IU873Support.frozen
#print IU873Support.plug
#print IU873Support.draw
#print IU873Support.Atomless
#print IU873Support.countableClass
#print IU873Support.Obstruction
#print IU873Support.suspects
#print IU873Support.Failure
#check IU873Support.sections
#check IU873Support.section_budget
#check IU873Support.omitted_all
#check IU873Support.labels
#check IU873Support.collision
#check IU873Support.finite_head
#check IU873Support.finite_essentials
#check IU873Support.meet
#check IU873Support.delete_rows
#check IU873Support.supports
#check IU873Support.common_set
#check IU873Support.support_iff
#check IU873Support.active_atomless
#check IU873Support.diffuse_half
#check IU873Support.missing_half
#check IU873Support.countable_fibre
#check IU873Support.draw_graph
#check IU873Support.avoids_cone
#check IU873Support.coded_obstruction
#check IU873Support.residual_halves
#check IU873Support.missing_suspects
#check IU873Support.suspects_miss
#check IU873Support.obstructionD
#check IU873Support.suspectsD
set_option pp.fullNames false
set_option pp.universes false
#print axioms IU873Support.small_boundary
#print axioms IU873Support.finite_head
#print axioms IU873Support.unused
#print axioms IU873Support.bounded_essentials
#print axioms IU873Support.finite_essentials
#print axioms IU873Support.eval
#print axioms IU873Support.evalV
#print axioms IU873Support.eval_covers
#print axioms IU873Support.listingValue
#print axioms IU873Support.listingD
#print axioms IU873Support.countableClass
#print axioms IU873Support.countable_fibre
#print axioms IU873Support.avoids_cone
#print axioms IU873Support.draw_graph
#print axioms IU873Support.discarded
#print axioms IU873Support.discV
#print axioms IU873Support.disc_mem
#print axioms IU873Support.not_essential
#print axioms IU873Support.row_shrink
#print axioms IU873Support.delete_rows
#print axioms IU873Support.diagonal
#print axioms IU873Support.diagonal_bit
#print axioms IU873Support.fixed_prefix
#print axioms IU873Support.row_finite
#print axioms IU873Support.diagonal_equal
#print axioms IU873Support.diagonal_cost
#print axioms IU873Support.away
#print axioms IU873Support.awayD
#print axioms IU873Support.seen
#print axioms IU873Support.seenD
#print axioms IU873Support.seen_away
#print axioms IU873Support.seen_mono
#print axioms IU873Support.sameMask
#print axioms IU873Support.seen_transfer
#print axioms IU873Support.budget
#print axioms IU873Support.budgetD
#print axioms IU873Support.budget_exists
#print axioms IU873Support.budget_transfer
#print axioms IU873Support.patch
#print axioms IU873Support.patchV
#print axioms IU873Support.patch_read
#print axioms IU873Support.patch_maps
#print axioms IU873Support.patch_eq
#print axioms IU873Support.typical
#print axioms IU873Support.typicalD
#print axioms IU873Support.supports
#print axioms IU873Support.size
#print axioms IU873Support.factors
#print axioms IU873Support.plug
#print axioms IU873Support.plugV
#print axioms IU873Support.plug_maps
#print axioms IU873Support.frozen
#print axioms IU873Support.frozenV
#print axioms IU873Support.frozen_maps
#print axioms IU873Support.draw
#print axioms IU873Support.drawV
#print axioms IU873Support.draw_eq
#print axioms IU873Support.same_draw
#print axioms IU873Support.changed
#print axioms IU873Support.fresh_sections
#print axioms IU873Support.Atomless
#print axioms IU873Support.active_atomless
#print axioms IU873Support.family
#print axioms IU873Support.together
#print axioms IU873Support.family_eq
#print axioms IU873Support.heavy_count
#print axioms IU873Support.section_budget
#print axioms IU873Support.sections
#print axioms IU873Support.shrink
#print axioms IU873Support.high
#print axioms IU873Support.high_mem
#print axioms IU873Support.proposal
#print axioms IU873Support.propD
#print axioms IU873Support.proposal_bit
#print axioms IU873Support.contains_high
#print axioms IU873Support.spanN
#print axioms IU873Support.advance
#print axioms IU873Support.advanceD
#print axioms IU873Support.chain
#print axioms IU873Support.chainD
#print axioms IU873Support.chain_zero
#print axioms IU873Support.chain_up
#print axioms IU873Support.grow_length
#print axioms IU873Support.chain_length
#print axioms IU873Support.chain_next
#print axioms IU873Support.chain_after
#print axioms IU873Support.swap_fair
#print axioms IU873Support.draw_swap
#print axioms IU873Support.draw_split
#print axioms IU873Support.draw_stable
#print axioms IU873Support.draw_base
#print axioms IU873Support.constantPart
#print axioms IU873Support.partD
#print axioms IU873Support.part_stable
#print axioms IU873Support.diffuse_half
#print axioms IU873Support.missing_half
#print axioms IU873Support.computed
#print axioms IU873Support.computedD
#print axioms IU873Support.computed_mem
#print axioms IU873Support.computed_sub
#print axioms IU873Support.joint_computed
#print axioms IU873Support.Agreement
#print axioms IU873Support.agreesD
#print axioms IU873Support.row_hits
#print axioms IU873Support.common_set
#print axioms IU873Support.support_iff
#print axioms IU873Support.atomlessD
#print axioms IU873Support.classD
#print axioms IU873Support.obstructionD
#print axioms IU873Support.suspectsD
#print axioms IU873Support.turn
#print axioms IU873Support.turn_in
#print axioms IU873Support.swapSlots
#print axioms IU873Support.swap_left
#print axioms IU873Support.swap_right
#print axioms IU873Support.mask
#print axioms IU873Support.maskV
#print axioms IU873Support.mask_mem
#print axioms IU873Support.row_mix
#print axioms IU873Support.same_rows
#print axioms IU873Support.singleton_full
#print axioms IU873Support.meet
#print axioms IU873Support.mix
#print axioms IU873Support.pairMix
#print axioms IU873Support.mixV
#print axioms IU873Support.mix_bit
#print axioms IU873Support.choices
#print axioms IU873Support.pair_sample
#print axioms IU873Support.mix_fair
#print axioms IU873Support.mix_pre
#print axioms IU873Support.resampled_fair
#print axioms IU873Support.pairV
#print axioms IU873Support.pair_join
#print axioms IU873Support.EqualOn
#print axioms IU873Support.Full
#print axioms IU873Support.outD
#print axioms IU873Support.equalD
#print axioms IU873Support.fullD
#print axioms IU873Support.EventuallySame
#print axioms IU873Support.sample_same
#print axioms IU873Support.output_same
#print axioms IU873Support.pair_same
#print axioms IU873Support.equal_stable
#print axioms IU873Support.disjoint_of_not_full
#print axioms IU873Support.freeze
#print axioms IU873Support.lowAt
#print axioms IU873Support.lowAtD
#print axioms IU873Support.Obstruction
#print axioms IU873Support.coded_obstruction
#print axioms IU873Support.residual_halves
#print axioms IU873Support.suspects
#print axioms IU873Support.missing_suspects
#print axioms IU873Support.suspects_miss
#print axioms IU873Support.hits
#print axioms IU873Support.hitsD
#print axioms IU873Support.hits_stable
#print axioms IU873Support.omitted
#print axioms IU873Support.omitted_all
#print axioms IU873Support.names
#print axioms IU873Support.namesD
#print axioms IU873Support.token
#print axioms IU873Support.tokenD
#print axioms IU873Support.CodeFor
#print axioms IU873Support.codeD
#print axioms IU873Support.Labels
#print axioms IU873Support.labels
#print axioms IU873Support.clash
#print axioms IU873Support.collision
#print axioms IU873Support.finite_support
#print axioms IU873Support.row_iff
#print axioms IU873Support.Failure
#print axioms IU873Support.remaining
#print axioms IU873Support.failure_of_missing_jump
#print axioms IU873Support.read_even
#print axioms IU873Support.read_odd
#print axioms IU873Support.joined
#print axioms IU873Support.sectionAt
#print axioms IU873Support.sectionD
#print axioms IU873Support.sectionL
#print axioms IU873Support.sectionSize
#print axioms IU873Support.heavy
#print axioms IU873Support.heavyD
#print axioms IU873Support.heavyL
#print axioms IU873Support.heavy_mono
#print axioms IU873Support.fibre
#print axioms IU873Support.fibreD
#print axioms IU873Support.fibreL
#print axioms IU873Support.fibre_count
