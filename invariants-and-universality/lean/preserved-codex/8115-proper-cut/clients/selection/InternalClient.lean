import CohenInternal.Selection
open CohenInternal
#check CohenInternal.massPC
#check CohenInternal.meetsPC
#check CohenInternal.cutoff_check
#check CohenInternal.meets_iff
#check CohenInternal.near_cutoffs
#check CohenInternal.missed_stages
#check CohenInternal.small_misses
#check CohenInternal.totalTail_stages
#check CohenInternal.totalTail_price
#check CohenInternal.summable
#check CohenInternal.deadlines
#check CohenInternal.certificatePC
#check CohenInternal.certificate_change
#check CohenInternal.simulation_stages
#check CohenInternal.simulation_sound
#check CohenInternal.simulation_complete
#check CohenInternal.random_down
#check CohenInternal.one_jump_bound
#check CohenInternal.double_jump_bound
#check CohenInternal.bothR
#check CohenInternal.bothL
#check CohenInternal.testBound.grow
#check CohenInternal.share.change
#check CohenInternal.share.shorter
#check CohenInternal.both_split
#check CohenInternal.combined
#check CohenInternal.share_double
#check CohenInternal.realized_grid
#check CohenInternal.full_unique
#check CohenInternal.trialCount
#check CohenInternal.bothCount
#check CohenInternal.boundPC
#check CohenInternal.two_queries
#check CohenInternal.tailPC
#check CohenInternal.positiveD
#check CohenInternal.tailShare.change
#check CohenInternal.tailShare.shorter
#check CohenInternal.isolated
#check CohenInternal.offerPC
#check CohenInternal.path_reduction
#check CohenInternal.positive_recovery
#check CohenInternal.failure_often
#check CohenInternal.bothSizeD
#check CohenInternal.shareD
#check CohenInternal.share.base
#check CohenInternal.sharePC
#check CohenInternal.advanceD
#check CohenInternal.accountD
#check CohenInternal.accountPC
#check CohenInternal.advanceStep
#check CohenInternal.account_zero
#check CohenInternal.account_succ
#check CohenInternal.account_agree
#check CohenInternal.small_of_not_share
#check CohenInternal.stakeR
#check CohenInternal.stakeL
#check CohenInternal.flat
#check CohenInternal.held
#check CohenInternal.cash_grow
#check CohenInternal.paidAt.later
#check CohenInternal.transport
#check CohenInternal.advance_price
#check CohenInternal.paidAt.back
#check CohenInternal.crossed_stages
#check CohenInternal.crossedR
#check CohenInternal.crossed_of_hit
#check CohenInternal.clearD
#check CohenInternal.clear.step
#check CohenInternal.portionR
#check CohenInternal.portionL
#check CohenInternal.later_hit
#check CohenInternal.portion_zero
#check CohenInternal.trial_parent
#check CohenInternal.trial_sep
#check CohenInternal.trial_child
#check CohenInternal.cash_children
#check CohenInternal.portion_split
#check CohenInternal.paidAt.fork
#check CohenInternal.exponent_le
#check CohenInternal.paidAt.hit
#check CohenInternal.cashD
#check CohenInternal.portionD
#check CohenInternal.pricedD
#check CohenInternal.priced.step
#check CohenInternal.priced.tree
#check CohenInternal.crossing_price
#check CohenInternal.bounded_crossings
#check CohenInternal.count_step
#check CohenInternal.count_mono
#check CohenInternal.stable_count
#check CohenInternal.no_sale
#check CohenInternal.eventually_below
#check CohenInternal.failure_low
#check CohenInternal.tailSmall_iff
#check CohenInternal.low_iff
#check CohenInternal.smallStepD
#check CohenInternal.lowD
#check CohenInternal.small.change
#check CohenInternal.small.base
#check CohenInternal.small.longer
#check CohenInternal.low.change
#check CohenInternal.smallStepPC
#check CohenInternal.tailSmallPC
#check CohenInternal.fiberR
#check CohenInternal.fiberL
#check CohenInternal.invoiceD
#check CohenInternal.invoice.trivial
#check CohenInternal.invoice.small
#check CohenInternal.invoice.step
#check CohenInternal.finite_cost
#check CohenInternal.requests_local
#check CohenInternal.requests_price
#check CohenInternal.stageVarD
#check CohenInternal.batch_bound
#check CohenInternal.pair_stage
#check CohenInternal.clashD
#check CohenInternal.clash.grow
#check CohenInternal.clash.move
#check CohenInternal.clash.exists
#check CohenInternal.differsD
#check CohenInternal.differs.grow
#check CohenInternal.separate_pair
#check CohenInternal.separate_batch
#check CohenInternal.chosen_unique
#check CohenInternal.smallD
#check CohenInternal.resolvesD
#check CohenInternal.resolves.grow
#check CohenInternal.resolve_one
#check CohenInternal.remainingR
#check CohenInternal.remainingL
#check CohenInternal.closed_price
#check CohenInternal.section_stages
#check CohenInternal.reserve_cutoffs
#check CohenInternal.enlarge_stages
#check CohenInternal.enlarge_hit
#check CohenInternal.pair_cost
#check CohenInternal.charge_down
#check CohenInternal.errorsR
#check CohenInternal.errors_price
#check CohenInternal.enlarge_price
#check CohenInternal.rejected_stages
#check CohenInternal.accepted_patch
#check CohenInternal.patch_sound
#check CohenInternal.component.raise
#check CohenInternal.patch_component
#check CohenInternal.combine_stages
#check CohenInternal.combine_price
#check CohenInternal.upper_stages
#check CohenInternal.avoid_rows
#check CohenInternal.runs_from_prefixes
#check CohenInternal.trial_ext
#check CohenInternal.smallStep_ext
#check CohenInternal.recordPC
#check CohenInternal.pull_stages
#check CohenInternal.pull_output
#check CohenInternal.pull_sound
#check CohenInternal.pull_complete
#check CohenInternal.challenge_iff
#check CohenInternal.committed_cover
#check CohenInternal.committed_avoid
#check CohenInternal.shifted_stages
#check CohenInternal.shifted_pick
#check CohenInternal.shifted_single
#check CohenInternal.reverse_avoid
#check CohenInternal.reverse_on_outputs
#check CohenInternal.reverse_blank
#check CohenInternal.passesD
#check CohenInternal.chooseFirst.single
#check CohenInternal.chosen_passes
#check CohenInternal.first_exists
#check CohenInternal.refutesD
#check CohenInternal.reject_table
#check CohenInternal.winner_stages
#check CohenInternal.winner_iff
#check CohenInternal.first_effective
#check CohenInternal.reverse_first
#check CohenInternal.failure_pair
#print axioms CohenInternal.massPC
#print axioms CohenInternal.meetsPC
#print axioms CohenInternal.cutoff_check
#print axioms CohenInternal.meets_iff
#print axioms CohenInternal.near_cutoffs
#print axioms CohenInternal.missed_stages
#print axioms CohenInternal.small_misses
#print axioms CohenInternal.totalTail_stages
#print axioms CohenInternal.totalTail_price
#print axioms CohenInternal.summable
#print axioms CohenInternal.deadlines
#print axioms CohenInternal.certificatePC
#print axioms CohenInternal.certificate_change
#print axioms CohenInternal.simulation_stages
#print axioms CohenInternal.simulation_sound
#print axioms CohenInternal.simulation_complete
#print axioms CohenInternal.random_down
#print axioms CohenInternal.one_jump_bound
#print axioms CohenInternal.double_jump_bound
#print axioms CohenInternal.bothR
#print axioms CohenInternal.bothL
#print axioms CohenInternal.testBound.grow
#print axioms CohenInternal.share.change
#print axioms CohenInternal.share.shorter
#print axioms CohenInternal.both_split
#print axioms CohenInternal.combined
#print axioms CohenInternal.share_double
#print axioms CohenInternal.realized_grid
#print axioms CohenInternal.full_unique
#print axioms CohenInternal.trialCount
#print axioms CohenInternal.bothCount
#print axioms CohenInternal.boundPC
#print axioms CohenInternal.two_queries
#print axioms CohenInternal.tailPC
#print axioms CohenInternal.positiveD
#print axioms CohenInternal.tailShare.change
#print axioms CohenInternal.tailShare.shorter
#print axioms CohenInternal.isolated
#print axioms CohenInternal.offerPC
#print axioms CohenInternal.path_reduction
#print axioms CohenInternal.positive_recovery
#print axioms CohenInternal.failure_often
#print axioms CohenInternal.bothSizeD
#print axioms CohenInternal.shareD
#print axioms CohenInternal.share.base
#print axioms CohenInternal.sharePC
#print axioms CohenInternal.advanceD
#print axioms CohenInternal.accountD
#print axioms CohenInternal.accountPC
#print axioms CohenInternal.advanceStep
#print axioms CohenInternal.account_zero
#print axioms CohenInternal.account_succ
#print axioms CohenInternal.account_agree
#print axioms CohenInternal.small_of_not_share
#print axioms CohenInternal.stakeR
#print axioms CohenInternal.stakeL
#print axioms CohenInternal.flat
#print axioms CohenInternal.held
#print axioms CohenInternal.cash_grow
#print axioms CohenInternal.paidAt.later
#print axioms CohenInternal.transport
#print axioms CohenInternal.advance_price
#print axioms CohenInternal.paidAt.back
#print axioms CohenInternal.crossed_stages
#print axioms CohenInternal.crossedR
#print axioms CohenInternal.crossed_of_hit
#print axioms CohenInternal.clearD
#print axioms CohenInternal.clear.step
#print axioms CohenInternal.portionR
#print axioms CohenInternal.portionL
#print axioms CohenInternal.later_hit
#print axioms CohenInternal.portion_zero
#print axioms CohenInternal.trial_parent
#print axioms CohenInternal.trial_sep
#print axioms CohenInternal.trial_child
#print axioms CohenInternal.cash_children
#print axioms CohenInternal.portion_split
#print axioms CohenInternal.paidAt.fork
#print axioms CohenInternal.exponent_le
#print axioms CohenInternal.paidAt.hit
#print axioms CohenInternal.cashD
#print axioms CohenInternal.portionD
#print axioms CohenInternal.pricedD
#print axioms CohenInternal.priced.step
#print axioms CohenInternal.priced.tree
#print axioms CohenInternal.crossing_price
#print axioms CohenInternal.bounded_crossings
#print axioms CohenInternal.count_step
#print axioms CohenInternal.count_mono
#print axioms CohenInternal.stable_count
#print axioms CohenInternal.no_sale
#print axioms CohenInternal.eventually_below
#print axioms CohenInternal.failure_low
#print axioms CohenInternal.tailSmall_iff
#print axioms CohenInternal.low_iff
#print axioms CohenInternal.smallStepD
#print axioms CohenInternal.lowD
#print axioms CohenInternal.small.change
#print axioms CohenInternal.small.base
#print axioms CohenInternal.small.longer
#print axioms CohenInternal.low.change
#print axioms CohenInternal.smallStepPC
#print axioms CohenInternal.tailSmallPC
#print axioms CohenInternal.fiberR
#print axioms CohenInternal.fiberL
#print axioms CohenInternal.invoiceD
#print axioms CohenInternal.invoice.trivial
#print axioms CohenInternal.invoice.small
#print axioms CohenInternal.invoice.step
#print axioms CohenInternal.finite_cost
#print axioms CohenInternal.requests_local
#print axioms CohenInternal.requests_price
#print axioms CohenInternal.stageVarD
#print axioms CohenInternal.batch_bound
#print axioms CohenInternal.pair_stage
#print axioms CohenInternal.clashD
#print axioms CohenInternal.clash.grow
#print axioms CohenInternal.clash.move
#print axioms CohenInternal.clash.exists
#print axioms CohenInternal.differsD
#print axioms CohenInternal.differs.grow
#print axioms CohenInternal.separate_pair
#print axioms CohenInternal.separate_batch
#print axioms CohenInternal.chosen_unique
#print axioms CohenInternal.smallD
#print axioms CohenInternal.resolvesD
#print axioms CohenInternal.resolves.grow
#print axioms CohenInternal.resolve_one
#print axioms CohenInternal.remainingR
#print axioms CohenInternal.remainingL
#print axioms CohenInternal.closed_price
#print axioms CohenInternal.section_stages
#print axioms CohenInternal.reserve_cutoffs
#print axioms CohenInternal.enlarge_stages
#print axioms CohenInternal.enlarge_hit
#print axioms CohenInternal.pair_cost
#print axioms CohenInternal.charge_down
#print axioms CohenInternal.errorsR
#print axioms CohenInternal.errors_price
#print axioms CohenInternal.enlarge_price
#print axioms CohenInternal.rejected_stages
#print axioms CohenInternal.accepted_patch
#print axioms CohenInternal.patch_sound
#print axioms CohenInternal.component.raise
#print axioms CohenInternal.patch_component
#print axioms CohenInternal.combine_stages
#print axioms CohenInternal.combine_price
#print axioms CohenInternal.upper_stages
#print axioms CohenInternal.avoid_rows
#print axioms CohenInternal.runs_from_prefixes
#print axioms CohenInternal.trial_ext
#print axioms CohenInternal.smallStep_ext
#print axioms CohenInternal.recordPC
#print axioms CohenInternal.pull_stages
#print axioms CohenInternal.pull_output
#print axioms CohenInternal.pull_sound
#print axioms CohenInternal.pull_complete
#print axioms CohenInternal.challenge_iff
#print axioms CohenInternal.committed_cover
#print axioms CohenInternal.committed_avoid
#print axioms CohenInternal.shifted_stages
#print axioms CohenInternal.shifted_pick
#print axioms CohenInternal.shifted_single
#print axioms CohenInternal.reverse_avoid
#print axioms CohenInternal.reverse_on_outputs
#print axioms CohenInternal.reverse_blank
#print axioms CohenInternal.passesD
#print axioms CohenInternal.chooseFirst.single
#print axioms CohenInternal.chosen_passes
#print axioms CohenInternal.first_exists
#print axioms CohenInternal.refutesD
#print axioms CohenInternal.reject_table
#print axioms CohenInternal.winner_stages
#print axioms CohenInternal.winner_iff
#print axioms CohenInternal.first_effective
#print axioms CohenInternal.reverse_first
#print axioms CohenInternal.failure_pair
