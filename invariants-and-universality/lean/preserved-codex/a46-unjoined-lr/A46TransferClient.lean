import MartinLR.Transfer.Selected
import MartinLR.Transfer.FromReport
import MartinLR.Transfer.NumericExclusion
import MartinLR.Transfer.ExcludeSecond
import MartinLR.Transfer.PrefixFormula
import MartinLR.Transfer.ActualSeries
import MartinLR.Transfer.SlotCount
import MartinLR.Transfer.FreshSchedule
import MartinLR.Transfer.GlobalCost
import MartinLR.Transfer.ChargeTotal
import MartinLR.Transfer.MeanStep
import MartinLR.Transfer.LateCount
import MartinLR.Transfer.SliceOracle
import MartinLR.Transfer.JointFree
import MartinLR.Transfer.MeshRecord
import MartinLR.Transfer.FreshGate
import MartinLR.Transfer.ChildGate
import MartinLR.Transfer.LateInterval
import MartinLR.Transfer.NameOracle
import MartinLR.Transfer.ActualLists
import MartinLR.Transfer.LateGood
import MartinLR.Transfer.WordOracle
import MartinLR.Transfer.SpoilCost
import MartinLR.Transfer.Concrete
import MartinLR.Transfer.AtGrid
import MartinLR.Transfer.ChildPrice
import MartinLR.Transfer.LastLimit
import MartinLR.Transfer.FromScheduler
import MartinLR.Transfer.VisitRead
import MartinLR.Transfer.TrialTail
import MartinLR.Transfer.ExactInverse
import MartinLR.Transfer.ExcludeFirst
import MartinLR.Transfer.Guesses
import MartinLR.Transfer.PredictionBound
import MartinLR.Transfer.Fair
import MartinLR.Transfer.Cascade
import MartinLR.Transfer.Heights
import MartinLR.Transfer.Integral
import MartinLR.Transfer.Descent
import MartinLR.Transfer.Rule
import MartinLR.Transfer.Fresh
import MartinLR.Transfer.Joined
import MartinLR.Transfer.Successor
import MartinLR.Transfer.Window
import MartinLR.Transfer.Hierarchy
import MartinLR.Transfer.Clopen
import MartinLR.Transfer.Defects
import MartinLR.Transfer.Rates
import MartinLR.Transfer.Decay
import MartinLR.Transfer.Conflicts
import MartinLR.Transfer.Limit
import MartinLR.Transfer.Block
import MartinLR.Transfer.Tilt
import MartinLR.Transfer.Second
import MartinLR.Transfer.First
import MartinLR.Transfer.Inverse
import MartinLR.Transfer.Order
import MartinLR.Transfer.Tails
open MartinLR.Transfer
#check Prediction.win_thin
#print axioms Prediction.win_thin
#check Prediction.allowance
#check Prediction.exceptional_null
#print axioms Prediction.exceptional_null
#check PathClass.proj
#check BitOrder.minimum_exists
#print axioms PathClass.proj
#print axioms BitOrder.minimum_exists
#check Inverse.random_preimage
#print axioms Inverse.random_preimage
#check Pool.first_minimization
#print axioms Pool.first_minimization
#check Pool.second_minimization
#print axioms Pool.second_minimization
#check Pool.positive_clean
#print axioms Pool.positive_clean
#check Tilt.inverse_square
#check Tilt.fair_comparison
#print axioms Tilt.inverse_square
#print axioms Tilt.fair_comparison
#check Block.atom
#check Block.crossing
#print axioms Block.atom
#print axioms Block.crossing
#check Limit.occupied_indicator
#check Limit.last_failure
#print axioms Limit.occupied_indicator
#print axioms Limit.last_failure
#check Spacing.total_price
#check Spacing.unique
#print axioms Spacing.total_price
#print axioms Spacing.unique
#check Trials.stratified
#check Trials.tail
#print axioms Trials.stratified
#print axioms Trials.tail
#check Rates.count_failures
#check Rates.square_cost
#check Rates.spacing_cost
#print axioms Rates.count_failures
#print axioms Rates.square_cost
#print axioms Rates.spacing_cost
#check Defects.segment_price
#print axioms Defects.segment_price
#check Defects.exceptional_null
#print axioms Defects.exceptional_null
#check BitOrder.earlier_iff
#print axioms BitOrder.earlier_iff
#check BitOrder.increasing
#print axioms BitOrder.increasing
#check BitOrder.random_lane
#print axioms BitOrder.random_lane
#check BitOrder.gap_late
#print axioms BitOrder.gap_late
#check Affine.effective
#print axioms Affine.effective
#check Affine.strict
#print axioms Affine.strict
#check Affine.reference
#print axioms Affine.reference
#check Hierarchy.bits_min
#print axioms Hierarchy.bits_min
#check Hierarchy.effective
#print axioms Hierarchy.effective
#check Hierarchy.together
#print axioms Hierarchy.together
#check Hierarchy.marked
#print axioms Hierarchy.marked
#check Hierarchy.global_mark
#print axioms Hierarchy.global_mark
#check Affine.one_lane
#print axioms Affine.one_lane
#check Affine.product_bound
#print axioms Affine.product_bound
#check Affine.measure
#print axioms Affine.measure
#check Affine.cost
#print axioms Affine.cost
#check Affine.preimage
#print axioms Affine.preimage
#check Affine.common_input
#print axioms Affine.common_input
#check Affine.unclipped
#print axioms Affine.unclipped
#check Affine.exact_count
#print axioms Affine.exact_count
#check Affine.fixed_input
#print axioms Affine.fixed_input
#check SignStream.before_slot
#print axioms SignStream.before_slot
#check SignStream.different
#print axioms SignStream.different
#check SignStream.freeze
#print axioms SignStream.freeze
#check SignStream.open_of_sections
#print axioms SignStream.open_of_sections
#check SignStream.sign_law
#print axioms SignStream.sign_law
#check Successor.row_price
#print axioms Successor.row_price
#check Affine.graph_total
#print axioms Affine.graph_total
#check Codes.row_price
#print axioms Codes.row_price
#check Codes.regular
#print axioms Codes.regular
#check Codes.certify
#print axioms Codes.certify
#check Codes.certificate_price
#print axioms Codes.certificate_price
#check Codes.null
#print axioms Codes.null
#check Codes.first_alternative
#print axioms Codes.first_alternative
#check affine_receiver
#print axioms affine_receiver
#check Limit.cost
#print axioms Limit.cost
#check Limit.at_draw
#print axioms Limit.at_draw
#check Limit.descent
#print axioms Limit.descent
#check Filtered.earlier
#print axioms Filtered.earlier
#check Filtered.atom
#print axioms Filtered.atom
#check Filtered.decision
#print axioms Filtered.decision
#check Fresh.fresh
#print axioms Fresh.fresh
#check Fresh.separated
#print axioms Fresh.separated
#check CDF.strict
#print axioms CDF.strict
#check CDF.reference
#print axioms CDF.reference
#check CDF.Steps.normalized
#print axioms CDF.Steps.normalized
#check CDF.signed
#print axioms CDF.signed
#check CDF.total_weight
#print axioms CDF.total_weight
#check CDF.Steps.narrow
#print axioms CDF.Steps.narrow
#check CDF.Steps.forward
#print axioms CDF.Steps.forward
#check CDF.Steps.inverse
#print axioms CDF.Steps.inverse
#check CDF.Overlap.support
#print axioms CDF.Overlap.support
#check CDF.Overlap.row
#print axioms CDF.Overlap.row
#check CDF.Overlap.column
#print axioms CDF.Overlap.column
#check CDF.Charge.cauchy
#print axioms CDF.Charge.cauchy
#check CDF.Charge.transfer
#print axioms CDF.Charge.transfer
#check CDF.Charge.signed
#print axioms CDF.Charge.signed
#check CDF.Kernel.compose
#print axioms CDF.Kernel.compose
#check CDF.Kernel.build
#print axioms CDF.Kernel.build
#check CDF.Kernel.follows
#print axioms CDF.Kernel.follows
#check CDF.Kernel.tickets
#print axioms CDF.Kernel.tickets
#check CDF.Kernel.signed_cost
#print axioms CDF.Kernel.signed_cost
#check CDF.Kernel.fair
#print axioms CDF.Kernel.fair
#check Spacing.progress
#print axioms Spacing.progress
#check Spacing.parameters
#print axioms Spacing.parameters
#check Spacing.midpoint
#print axioms Spacing.midpoint
#check Signs.hit
#print axioms Signs.hit
#check Signs.win
#print axioms Signs.win
#check Signs.interval_win
#print axioms Signs.interval_win
#check Signs.rare
#print axioms Signs.rare
#check Signs.survivors
#print axioms Signs.survivors
#check Settling.readPC
#print axioms Settling.readPC
#check Settling.approximation
#print axioms Settling.approximation
#check Settling.early
#print axioms Settling.early
#check Settling.massPC
#print axioms Settling.massPC
#check Settling.clock
#print axioms Settling.clock
#check Settling.drift_cost
#print axioms Settling.drift_cost
#check Settling.late_cost
#print axioms Settling.late_cost
#check Settling.simultaneous
#print axioms Settling.simultaneous
#check Settling.guesses
#print axioms Settling.guesses
#check Reports.uniform
#print axioms Reports.uniform
#check Reports.bounded
#print axioms Reports.bounded
#check Reports.slots
#print axioms Reports.slots
#check Reports.Slots.finite
#print axioms Reports.Slots.finite
#check Reports.finite_on_positive
#print axioms Reports.finite_on_positive
#check Reports.exclude_first
#print axioms Reports.exclude_first
#check CDF.Kernel.Mesh.layers
#print axioms CDF.Kernel.Mesh.layers
#check CDF.Kernel.Mesh.realize
#print axioms CDF.Kernel.Mesh.realize
#check CDF.Kernel.Mesh.lift_fit
#print axioms CDF.Kernel.Mesh.lift_fit
#check CDF.Kernel.Mesh.graph_iff
#print axioms CDF.Kernel.Mesh.graph_iff
#check CDF.Kernel.Mesh.force_cells
#print axioms CDF.Kernel.Mesh.force_cells
#check CDF.Kernel.Mesh.fair_exact
#print axioms CDF.Kernel.Mesh.fair_exact
#check CDF.Kernel.Mesh.inverse_exact
#print axioms CDF.Kernel.Mesh.inverse_exact
#check CDF.Kernel.Mesh.irrational
#print axioms CDF.Kernel.Mesh.irrational
#check CDF.Kernel.Mesh.unique_output
#print axioms CDF.Kernel.Mesh.unique_output
#check CDF.Kernel.Mesh.inputs
#print axioms CDF.Kernel.Mesh.inputs
#check CDF.Kernel.Mesh.outputs
#print axioms CDF.Kernel.Mesh.outputs
#check CDF.Kernel.Mesh.forward
#print axioms CDF.Kernel.Mesh.forward
#check CDF.Kernel.Mesh.inverse
#print axioms CDF.Kernel.Mesh.inverse
#check CDF.Kernel.Mesh.price_seen
#print axioms CDF.Kernel.Mesh.price_seen
#check CDF.Kernel.Mesh.found_iff
#print axioms CDF.Kernel.Mesh.found_iff
#check CDF.Kernel.Mesh.fixed_input
#print axioms CDF.Kernel.Mesh.fixed_input
#check CDF.Kernel.Mesh.Trial.price
#print axioms CDF.Kernel.Mesh.Trial.price
#check CDF.Kernel.Mesh.Trial.record
#print axioms CDF.Kernel.Mesh.Trial.record
#check CDF.Kernel.Mesh.Trial.chance
#print axioms CDF.Kernel.Mesh.Trial.chance
#check CDF.Kernel.Mesh.Trial.bound_trials
#print axioms CDF.Kernel.Mesh.Trial.bound_trials
#check CDF.Kernel.Mesh.Trial.finite_count
#print axioms CDF.Kernel.Mesh.Trial.finite_count
#check MartinLR.Grid.Schedule.Replay.scheduler
#print axioms MartinLR.Grid.Schedule.Replay.scheduler
#check Codes.raw_score
#print axioms Codes.raw_score
#check Codes.scheduler_defect
#print axioms Codes.scheduler_defect
#check Visits.visit_exists
#print axioms Visits.visit_exists
#check Visits.Visit.unique
#print axioms Visits.Visit.unique
#check Visits.pointPC
#print axioms Visits.pointPC
#check Visits.configPC
#print axioms Visits.configPC
#check Visits.config_at
#print axioms Visits.config_at
#check Visits.resolutionPC
#print axioms Visits.resolutionPC
#check Visits.valWindow
#print axioms Visits.valWindow
#check Visits.valStream
#print axioms Visits.valStream
#check Visits.menuPC
#print axioms Visits.menuPC
#check Visits.read
#print axioms Visits.read
#check Visits.reportPC
#print axioms Visits.reportPC
#check Visits.problem_defect
#print axioms Visits.problem_defect
#check Visits.root_fails
#print axioms Visits.root_fails
#check Visits.alternatives
#print axioms Visits.alternatives
#check Visits.from_scheduler
#print axioms Visits.from_scheduler
#check Visits.leaf_fair
#print axioms Visits.leaf_fair
#check Visits.collapsed
#print axioms Visits.collapsed
#check Visits.terminal
#print axioms Visits.terminal
#check Visits.leaves
#print axioms Visits.leaves
#check Visits.no_leaf
#print axioms Visits.no_leaf
#check Visits.next_call
#print axioms Visits.next_call
#check Visits.child_call
#print axioms Visits.child_call
#check Visits.child_processed
#print axioms Visits.child_processed
#check Visits.failsD
#print axioms Visits.failsD
#check Visits.late_limits
#print axioms Visits.late_limits
#check Visits.starts
#print axioms Visits.starts
#check Visits.gap
#print axioms Visits.gap
#check Visits.place
#print axioms Visits.place
#check Visits.disjoint
#print axioms Visits.disjoint
#check Visits.livePart
#print axioms Visits.livePart
#check Visits.sum_portion
#print axioms Visits.sum_portion
#check Visits.sum_component
#print axioms Visits.sum_component
#check Visits.packed_size
#print axioms Visits.packed_size
#check Visits.amount_part
#print axioms Visits.amount_part
#check Visits.lost
#print axioms Visits.lost
#check Visits.branches
#print axioms Visits.branches
#check Visits.word_cap
#print axioms Visits.word_cap
#check Visits.resampled_eq
#print axioms Visits.resampled_eq
#check Visits.erased_iff
#print axioms Visits.erased_iff
#check Visits.erased_prefix
#print axioms Visits.erased_prefix
#check Visits.valid_table
#print axioms Visits.valid_table
#check Visits.keep_eq
#print axioms Visits.keep_eq
#check Visits.at_grid
#print axioms Visits.at_grid
#check Visits.late_grid
#print axioms Visits.late_grid
#check Visits.reported_split
#print axioms Visits.reported_split
#check Visits.occupationD
#print axioms Visits.occupationD
#check Visits.separated
#print axioms Visits.separated
#check Visits.after_observations
#print axioms Visits.after_observations
#check Visits.rollBox
#print axioms Visits.rollBox
#check Visits.rolled
#print axioms Visits.rolled
#check Visits.from_residual
#print axioms Visits.from_residual
#check Visits.Binary.read_row
#print axioms Visits.Binary.read_row
#check Visits.Binary.price
#print axioms Visits.Binary.price
#check Visits.exceptionVar
#print axioms Visits.exceptionVar
#check Visits.error_eq
#print axioms Visits.error_eq
#check Visits.spoilR
#print axioms Visits.spoilR
#check Visits.spoilL
#print axioms Visits.spoilL
#check Visits.fair_draw
#print axioms Visits.fair_draw
#check Visits.spoil_price
#print axioms Visits.spoil_price
#check Visits.found
#print axioms Visits.found
#check Visits.branchPC
#print axioms Visits.branchPC
#check Visits.branch_ok
#print axioms Visits.branch_ok
#check Visits.Test.Geometry.win
#print axioms Visits.Test.Geometry.win
#check Visits.Test.BookPC.exceptionPC
#print axioms Visits.Test.BookPC.exceptionPC
#check Visits.wordPC
#print axioms Visits.wordPC
#check Visits.portionPC
#print axioms Visits.portionPC
#check Visits.capacityPC
#print axioms Visits.capacityPC
#check Visits.geometryPC
#print axioms Visits.geometryPC
#check Visits.resampledPC
#print axioms Visits.resampledPC
#check Visits.erasedPC
#print axioms Visits.erasedPC
#check Visits.bookPC
#print axioms Visits.bookPC
#check Visits.errorPC
#print axioms Visits.errorPC
#check Visits.rollPC
#print axioms Visits.rollPC
#check Visits.issuePC
#print axioms Visits.issuePC
#check Visits.Test.cardPC
#print axioms Visits.Test.cardPC
#check Visits.Test.summable
#print axioms Visits.Test.summable
#check Visits.issue_tail
#print axioms Visits.issue_tail
#check Visits.clean
#print axioms Visits.clean
#check Visits.late_good
#print axioms Visits.late_good
#check Visits.selected_residual
#print axioms Visits.selected_residual
#check Visits.Chunks.simultaneous
#print axioms Visits.Chunks.simultaneous
#check Visits.Chunks.avg_cap
#print axioms Visits.Chunks.avg_cap
#check Visits.Chunks.avg_dominates
#print axioms Visits.Chunks.avg_dominates
#check Visits.Chunks.len_small
#print axioms Visits.Chunks.len_small
#check Visits.Chunks.list_cap
#print axioms Visits.Chunks.list_cap
#check Visits.Chunks.Words.exact_word
#print axioms Visits.Chunks.Words.exact_word
#check Visits.Chunks.genuine
#print axioms Visits.Chunks.genuine
#check Visits.Chunks.ranks
#print axioms Visits.Chunks.ranks
#check Visits.Chunks.pruned
#print axioms Visits.Chunks.pruned
#check Visits.Chunks.listed
#print axioms Visits.Chunks.listed
#check Visits.Chunks.interval
#print axioms Visits.Chunks.interval
#check Visits.separated_full
#print axioms Visits.separated_full
#check Visits.Allocation.finished
#print axioms Visits.Allocation.finished
#check Visits.Allocation.spaced
#print axioms Visits.Allocation.spaced
#check Visits.Allocation.price
#print axioms Visits.Allocation.price
#check Visits.Allocation.conflict_price
#print axioms Visits.Allocation.conflict_price
#check Visits.Chunks.names_eq
#print axioms Visits.Chunks.names_eq
#check Visits.Chunks.leastPC
#print axioms Visits.Chunks.leastPC
#check Visits.Chunks.listed_level
#print axioms Visits.Chunks.listed_level
#check Visits.Chunks.namesPC
#print axioms Visits.Chunks.namesPC
#check Visits.Allocation.Record.ambiguous
#print axioms Visits.Allocation.Record.ambiguous
#check Visits.Allocation.alarmPC
#print axioms Visits.Allocation.alarmPC
#check Visits.Allocation.alarmL
#print axioms Visits.Allocation.alarmL
#check Visits.Allocation.hazard_price
#print axioms Visits.Allocation.hazard_price
#check Visits.Allocation.alarm_free
#print axioms Visits.Allocation.alarm_free
#check Visits.Allocation.late_interval
#print axioms Visits.Allocation.late_interval
#check Visits.Allocation.safe_residual
#print axioms Visits.Allocation.safe_residual
#check Visits.landing
#print axioms Visits.landing
#check Visits.Book.keep
#print axioms Visits.Book.keep
#check Visits.Book.keeps_children
#print axioms Visits.Book.keeps_children
#check Visits.Book.picked
#print axioms Visits.Book.picked
#check Visits.Book.ordered
#print axioms Visits.Book.ordered
#check Visits.Book.protected_rows
#print axioms Visits.Book.protected_rows
#check Visits.Book.below_first
#print axioms Visits.Book.below_first
#check Visits.Book.inputEq
#print axioms Visits.Book.inputEq
#check Visits.Book.amounts_eq
#print axioms Visits.Book.amounts_eq
#check Visits.Book.accepts
#print axioms Visits.Book.accepts
#check Visits.Book.decision
#print axioms Visits.Book.decision
#check Visits.Book.usable
#print axioms Visits.Book.usable
#check Visits.Book.in_range
#print axioms Visits.Book.in_range
#check Visits.Book.active_index
#print axioms Visits.Book.active_index
#check Visits.Book.prefix_score
#print axioms Visits.Book.prefix_score
#check Visits.Book.nextD
#print axioms Visits.Book.nextD
#check Visits.Book.outputD
#print axioms Visits.Book.outputD
#check Visits.Book.passes_at
#print axioms Visits.Book.passes_at
#check Visits.Book.true_word
#print axioms Visits.Book.true_word
#check Visits.Book.price
#print axioms Visits.Book.price
#check Visits.Book.alternative
#print axioms Visits.Book.alternative
#check Visits.Book.presentPC
#print axioms Visits.Book.presentPC
#check Visits.Book.nextPC
#print axioms Visits.Book.nextPC
#check Visits.Book.outputPC
#print axioms Visits.Book.outputPC
#check Visits.Book.usedPC
#print axioms Visits.Book.usedPC
#check Visits.Book.all_earlier
#print axioms Visits.Book.all_earlier
#check Visits.Book.previous_below
#print axioms Visits.Book.previous_below
#check Visits.Book.local_erased
#print axioms Visits.Book.local_erased
#check Visits.Book.names_same
#print axioms Visits.Book.names_same
#check Visits.Book.valid_same
#print axioms Visits.Book.valid_same
#check Visits.Book.output_same
#print axioms Visits.Book.output_same
#check Visits.Book.trial_nonzero
#print axioms Visits.Book.trial_nonzero
#check Visits.Book.ordered_trials
#print axioms Visits.Book.ordered_trials
#check Visits.Book.run_eq
#print axioms Visits.Book.run_eq
#check Visits.Book.block_price
#print axioms Visits.Book.block_price
#check Register.ordered
#print axioms Register.ordered
#check Register.recover
#print axioms Register.recover
#check Register.array_eq
#print axioms Register.array_eq
#check Register.free
#print axioms Register.free
#check Register.transfer
#print axioms Register.transfer
#check Register.Threshold.valid
#print axioms Register.Threshold.valid
#check Register.Threshold.least
#print axioms Register.Threshold.least
#check Visits.Book.function_draw
#print axioms Visits.Book.function_draw
#check Visits.Book.function_actual
#print axioms Visits.Book.function_actual
#check Visits.Book.mesh_price
#print axioms Visits.Book.mesh_price
#check Visits.Book.frozen
#print axioms Visits.Book.frozen
#check Visits.Book.choice_frozen
#print axioms Visits.Book.choice_frozen
#check Visits.Book.valid_choice
#print axioms Visits.Book.valid_choice
#check Visits.Book.trial_chance
#print axioms Visits.Book.trial_chance
#check Visits.Book.extract_rows
#print axioms Visits.Book.extract_rows
#check Visits.Book.fixed_input
#print axioms Visits.Book.fixed_input
#check Visits.Book.predict
#print axioms Visits.Book.predict
#check Register.read_restore
#print axioms Register.read_restore
#check Register.val_assign
#print axioms Register.val_assign
#check Register.val_restore
#print axioms Register.val_restore
#check Register.changed
#print axioms Register.changed
#check Register.fixedHistory
#print axioms Register.fixedHistory
#check Register.joint_free
#print axioms Register.joint_free
#check Visits.Book.pick_same
#print axioms Visits.Book.pick_same
#check Visits.Book.trackD
#print axioms Visits.Book.trackD
#check Visits.Book.right_track
#print axioms Visits.Book.right_track
#check Visits.Book.track_present
#print axioms Visits.Book.track_present
#check Visits.Book.track_same
#print axioms Visits.Book.track_same
#check Register.packPC
#print axioms Register.packPC
#check Register.encodePC
#print axioms Register.encodePC
#check Register.putPC
#print axioms Register.putPC
#check Register.Threshold.choosePC
#print axioms Register.Threshold.choosePC
#check Visits.Book.saved_info
#print axioms Visits.Book.saved_info
#check Visits.Book.award_iff
#print axioms Visits.Book.award_iff
#check Visits.Book.award_le
#print axioms Visits.Book.award_le
#check Visits.Book.credit_win
#print axioms Visits.Book.credit_win
#check Visits.Book.prior_award
#print axioms Visits.Book.prior_award
#check Visits.Book.trace_iff
#print axioms Visits.Book.trace_iff
#check Visits.Book.exposed
#print axioms Visits.Book.exposed
#check Visits.Book.experiment
#print axioms Visits.Book.experiment
#check Visits.Book.trackPC
#print axioms Visits.Book.trackPC
#check Visits.Book.eligiblePC
#print axioms Visits.Book.eligiblePC
#check Visits.Book.minMatchPC
#print axioms Visits.Book.minMatchPC
#check Visits.Book.slicePC
#print axioms Visits.Book.slicePC
#check Visits.Book.sizePC
#print axioms Visits.Book.sizePC
#check Visits.Book.refinePC
#print axioms Visits.Book.refinePC
#check Visits.Book.functionPC
#print axioms Visits.Book.functionPC
#check Visits.Book.choicePC
#print axioms Visits.Book.choicePC
#check CDF.Kernel.Mesh.meshPC
#print axioms CDF.Kernel.Mesh.meshPC
#check CDF.Kernel.Mesh.seenPC
#print axioms CDF.Kernel.Mesh.seenPC
#check CDF.Kernel.Mesh.trialPC
#print axioms CDF.Kernel.Mesh.trialPC
#check Visits.Test.open_summable
#print axioms Visits.Test.open_summable
#check Visits.Book.awardPC
#print axioms Visits.Book.awardPC
#check Visits.Book.real_data
#print axioms Visits.Book.real_data
#check Visits.Book.credits
#print axioms Visits.Book.credits
#check Visits.Book.fixed_cost
#print axioms Visits.Book.fixed_cost
#check Visits.Book.failedPC
#print axioms Visits.Book.failedPC
#check Visits.Book.failed_price
#print axioms Visits.Book.failed_price
#check Visits.Book.trial_tail
#print axioms Visits.Book.trial_tail
#check Visits.Book.counted
#print axioms Visits.Book.counted
#check Visits.Book.no_short
#print axioms Visits.Book.no_short
#check Visits.Book.late_count
#print axioms Visits.Book.late_count
#check Register.involutive
#print axioms Register.involutive
#check Register.free_average
#print axioms Register.free_average
#check Register.mean_mass
#print axioms Register.mean_mass
#check Register.assigned
#print axioms Register.assigned
#check Register.prefix_write
#print axioms Register.prefix_write
#check CDF.Kernel.Mesh.Comparison.exact_bound
#print axioms CDF.Kernel.Mesh.Comparison.exact_bound
#check CDF.Kernel.Mesh.Comparison.plain
#print axioms CDF.Kernel.Mesh.Comparison.plain
#check Register.lifted
#print axioms Register.lifted
#check Register.mean_step
#print axioms Register.mean_step
#check Register.coding
#print axioms Register.coding
#check Register.estimateD
#print axioms Register.estimateD
#check Register.diagonal
#print axioms Register.diagonal
#check Register.Estimate.step
#print axioms Register.Estimate.step
#check Register.iterate
#print axioms Register.iterate
#check Register.integrate
#print axioms Register.integrate
#check Register.clopen
#print axioms Register.clopen
#check Register.Bill.price
#print axioms Register.Bill.price
#check Register.Bill.sum_bound
#print axioms Register.Bill.sum_bound
#check Register.Bill.total_fee
#print axioms Register.Bill.total_fee
#check Register.Bill.schedule
#print axioms Register.Bill.schedule
#check Register.compare_rows
#print axioms Register.compare_rows
#check Register.Move.enter
#print axioms Register.Move.enter
#check Register.Move.unchanged
#print axioms Register.Move.unchanged
#check Register.Move.compare
#print axioms Register.Move.compare
#check Register.Sequence.strict
#print axioms Register.Sequence.strict
#check Register.Sequence.unique
#print axioms Register.Sequence.unique
#check Register.Sequence.update
#print axioms Register.Sequence.update
#check Register.Sequence.bound
#print axioms Register.Sequence.bound
#check Register.Sequence.limit
#print axioms Register.Sequence.limit
#check Register.Sequence.finite_forcing
#print axioms Register.Sequence.finite_forcing
#check Register.Sequence.cost
#print axioms Register.Sequence.cost
#check Register.Sequence.preimage
#print axioms Register.Sequence.preimage
#check Visits.Book.accepted
#print axioms Visits.Book.accepted
#check Visits.Book.local_params
#print axioms Visits.Book.local_params
#check Visits.Book.regular_action
#print axioms Visits.Book.regular_action
#check Visits.Guard.future
#print axioms Visits.Guard.future
#check Visits.Guard.barrier
#print axioms Visits.Guard.barrier
#check Visits.Guard.reverse_siblings
#print axioms Visits.Guard.reverse_siblings
#check Visits.Book.reserved_root
#print axioms Visits.Book.reserved_root
#check Visits.Book.irreversible
#print axioms Visits.Book.irreversible
#check Visits.Book.ticket
#print axioms Visits.Book.ticket
#check Visits.Book.same_marker
#print axioms Visits.Book.same_marker
#check Visits.Book.no_interleave
#print axioms Visits.Book.no_interleave
#check Visits.Book.deadline
#print axioms Visits.Book.deadline
#check Visits.Book.within
#print axioms Visits.Book.within
#check Visits.Book.between
#print axioms Visits.Book.between
#check Visits.Book.Slots.eligiblePC
#print axioms Visits.Book.Slots.eligiblePC
#check Visits.Book.Slots.processedPC
#print axioms Visits.Book.Slots.processedPC
#check Visits.Book.Slots.posPC
#print axioms Visits.Book.Slots.posPC
#check Visits.Book.Slots.entry_iff
#print axioms Visits.Book.Slots.entry_iff
#check Visits.Book.Slots.before_position
#print axioms Visits.Book.Slots.before_position
#check Visits.Book.Slots.unique
#print axioms Visits.Book.Slots.unique
#check Visits.Book.Slots.happensPC
#print axioms Visits.Book.Slots.happensPC
#check Visits.Book.Slots.codePC
#print axioms Visits.Book.Slots.codePC
#check Visits.Book.Slots.stable
#print axioms Visits.Book.Slots.stable
#check Visits.Book.Slots.packetPC
#print axioms Visits.Book.Slots.packetPC
#check Visits.Book.Slots.packet_read
#print axioms Visits.Book.Slots.packet_read
#check Visits.Book.Slots.action_eq
#print axioms Visits.Book.Slots.action_eq
#check Visits.Book.Slots.row
#print axioms Visits.Book.Slots.row
#check Visits.Book.Slots.sound
#print axioms Visits.Book.Slots.sound
#check Visits.Book.Slots.ordered
#print axioms Visits.Book.Slots.ordered
#check Visits.Book.Slots.stopPC
#print axioms Visits.Book.Slots.stopPC
#check Visits.Book.Slots.stable_program
#print axioms Visits.Book.Slots.stable_program
#check Visits.Book.Slots.codeD
#print axioms Visits.Book.Slots.codeD
#check Visits.Book.Slots.capacity
#print axioms Visits.Book.Slots.capacity
#check Visits.Book.Slots.span_bound
#print axioms Visits.Book.Slots.span_bound
#check Visits.Book.Slots.used_bound
#print axioms Visits.Book.Slots.used_bound
#check Visits.Book.Slots.rule_eq
#print axioms Visits.Book.Slots.rule_eq
#check Visits.Book.Slots.dataPC
#print axioms Visits.Book.Slots.dataPC
#check Visits.Book.Slots.frame_local
#print axioms Visits.Book.Slots.frame_local
#check Visits.Book.Slots.reportPC
#print axioms Visits.Book.Slots.reportPC
#check Visits.Book.Slots.value_eq
#print axioms Visits.Book.Slots.value_eq
#check Visits.Book.Slots.value_le
#print axioms Visits.Book.Slots.value_le
#check Visits.Book.Slots.read_program
#print axioms Visits.Book.Slots.read_program
#check Visits.Book.Slots.touches_iff
#print axioms Visits.Book.Slots.touches_iff
#check Visits.Book.Slots.info_at
#print axioms Visits.Book.Slots.info_at
#check Visits.Book.Slots.maps_iff
#print axioms Visits.Book.Slots.maps_iff
#check Visits.Book.Slots.cellPC
#print axioms Visits.Book.Slots.cellPC
#check Visits.Book.Slots.segmentD
#print axioms Visits.Book.Slots.segmentD
#check Visits.Book.Slots.frontD
#print axioms Visits.Book.Slots.frontD
#check Visits.Book.Slots.series
#print axioms Visits.Book.Slots.series
#check Visits.Book.Slots.price
#print axioms Visits.Book.Slots.price
#check Visits.Book.Slots.strict
#print axioms Visits.Book.Slots.strict
#check Visits.Book.Slots.Joint.effective
#print axioms Visits.Book.Slots.Joint.effective
#check Visits.Book.Slots.Joint.graph_eq
#print axioms Visits.Book.Slots.Joint.graph_eq
#check Visits.Book.Slots.Joint.graph_cost
#print axioms Visits.Book.Slots.Joint.graph_cost
#check Visits.Book.Slots.Joint.graph_strict
#print axioms Visits.Book.Slots.Joint.graph_strict
#check Visits.Book.Slots.Forecast.history_iff
#print axioms Visits.Book.Slots.Forecast.history_iff
#check Visits.Book.Slots.Forecast.same_run
#print axioms Visits.Book.Slots.Forecast.same_run
#check Visits.Book.Slots.Forecast.value_same
#print axioms Visits.Book.Slots.Forecast.value_same
#check Visits.Book.Slots.Forecast.history
#print axioms Visits.Book.Slots.Forecast.history
#check Visits.Book.Slots.Forecast.possible
#print axioms Visits.Book.Slots.Forecast.possible
#check Visits.Book.Slots.Forecast.results
#print axioms Visits.Book.Slots.Forecast.results
#check Visits.Book.Slots.Forecast.historyD
#print axioms Visits.Book.Slots.Forecast.historyD
#check Visits.Book.Slots.Forecast.bidIn
#print axioms Visits.Book.Slots.Forecast.bidIn
#check Visits.Book.Slots.Forecast.reveal
#print axioms Visits.Book.Slots.Forecast.reveal
#check Visits.Book.Slots.Forecast.predict_at
#print axioms Visits.Book.Slots.Forecast.predict_at
#check Visits.Book.Slots.Forecast.sign_result
#print axioms Visits.Book.Slots.Forecast.sign_result
#check Visits.Book.Slots.Forecast.trial_bet
#print axioms Visits.Book.Slots.Forecast.trial_bet
#check Visits.Book.Slots.Forecast.winner
#print axioms Visits.Book.Slots.Forecast.winner
#check Visits.Book.Slots.Forecast.exceptional
#print axioms Visits.Book.Slots.Forecast.exceptional
#check Reports.Account.total
#print axioms Reports.Account.total
#check Reports.Account.properties
#print axioms Reports.Account.properties
#check Reports.Account.wins
#print axioms Reports.Account.wins
#check Reports.exclude_second
#print axioms Reports.exclude_second
#check Visits.Book.Slots.Forecast.Numeric.tested
#print axioms Visits.Book.Slots.Forecast.Numeric.tested
#check Visits.Book.Slots.Forecast.Numeric.scores
#print axioms Visits.Book.Slots.Forecast.Numeric.scores
#check Visits.Book.Slots.Forecast.Numeric.win
#print axioms Visits.Book.Slots.Forecast.Numeric.win
#check Visits.Book.Slots.Forecast.Numeric.exceptional
#print axioms Visits.Book.Slots.Forecast.Numeric.exceptional
#check Reports.exclude_recorded
#print axioms Reports.exclude_recorded
#check Visits.Book.Slots.Forecast.Numeric.price_iff
#print axioms Visits.Book.Slots.Forecast.Numeric.price_iff
#check Visits.Book.Slots.Forecast.Numeric.testedD
#print axioms Visits.Book.Slots.Forecast.Numeric.testedD
#check Visits.Book.Slots.Forecast.Numeric.scoresD
#print axioms Visits.Book.Slots.Forecast.Numeric.scoresD
#check Reports.Selection.tree_index
#print axioms Reports.Selection.tree_index
#check Reports.Selection.collectionD
#print axioms Reports.Selection.collectionD
#check Reports.Selection.recordD
#print axioms Reports.Selection.recordD
#check Reports.Selection.from_report
#print axioms Reports.Selection.from_report
#check Reports.Selection.inModel
#print axioms Reports.Selection.inModel
#check Reports.Selection.compact
#print axioms Reports.Selection.compact
#check Reports.Selection.reader
#print axioms Reports.Selection.reader
#check Reports.Selection.uniform
#print axioms Reports.Selection.uniform
#check Reports.Selection.bounded
#print axioms Reports.Selection.bounded
#check Reports.Selection.slots
#print axioms Reports.Selection.slots
#check Reports.Selection.rows
#print axioms Reports.Selection.rows
#check Reports.Selection.exclude_at
#print axioms Reports.Selection.exclude_at
#check Reports.Selection.exclude_selected
#print axioms Reports.Selection.exclude_selected
