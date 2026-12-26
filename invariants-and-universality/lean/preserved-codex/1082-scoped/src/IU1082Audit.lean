import IU1082Client

set_option pp.fullNames true
#check IUActualGroundForcing.ModelsGround
#check IUActualGroundForcing.ground_atomic_eq
#check IUActualGroundForcing.ground_atomic_mem
#check IUActualGroundForcing.ground_table
#check IUActualGroundForcing.same_extension_reader
#check IU1071Corrected.printed_finite_readout_10_7_1
#check IU1082.RandomStage
#check IU1082.RandomFragment.stage
#check IU1082.RandomModel.unique
#check IU1082.R
#check IU1082.RandomModel.generic
#check IU1082.RandomModel.ext
#check IU1082.RandomModel.E
#check IU1082.RandomModel.E_borel
#check IU1082.RandomModel.E_countable
#check IU1082.RandomModel.E_equivalence
#check IU1082.RandomModel.InExt
#check IU1082.RandomModel.boolean_values
#check IU1082.RandomModel.bits_val
#check IU1082.RandomModel.bank
#check IU1082.RandomModel.realization
#check IU1082.PullbackClosure.invariant
#check IU1082.Symmetry.child
#check IU1082.Symmetry.mask
#check IU1082.FiniteFragment.total
#check IU1082.success_graph
#check IU1082.read_one
#check IU1082.countable_intersection
#check IU1082.read_source
#check IU1082.random_preserves_omegaOne
#check IU1082.CTM.real_name
#check IU1082.CTM.related_readout
#check IU1082.printed_10_8_2
#check IU1082.section_10_8_2
#check IU1082.source_reals
#check IU1082.no_weak_reduction
#check IU1082.omega_one_inequality
#print IU1082.Weak
#print IU1082.SourceInclusion
#print IU1082.Printed
#print IU1082.RandomFragment
#print IU1082.CTM
#print IU1082.FiniteFragment
#print IU1082.Counted.Recursion
#print IU1082.Section1082
#print axioms IUActualGroundForcing.ground_atomic_eq
#print axioms IUActualGroundForcing.ground_atomic_mem
#print axioms IUActualGroundForcing.ground_table
#print axioms IUActualGroundForcing.same_extension_reader
#print axioms IU1071Corrected.printed_finite_readout_10_7_1
#print axioms IU1082.nat_injective
#print axioms IU1082.mem_real
#print axioms IU1082.real_injective
#print axioms IU1082.mem_graph
#print axioms IU1082.graph_injective
#print axioms IU1082.Code.raw_injective
#print axioms IU1082.Code.measurable
#print axioms IU1082.Code.denote_meet
#print axioms IU1082.Code.denote_empty
#print axioms IU1082.R_measurable
#print axioms IU1082.R_ae
#print axioms IU1082.Dyadic.exists_majority
#print axioms IU1082.Dyadic.intersect
#print axioms IU1082.check_hn
#print axioms IU1082.val_check
#print axioms IU1082.RandomModel.second
#print axioms IU1082.RandomModel.graph_mem
#print axioms IU1082.RandomModel.neg_mem
#print axioms IU1082.RandomModel.diff_mem
#print axioms IU1082.RandomModel.refine_le
#print axioms IU1082.RandomModel.upwards
#print axioms IU1082.RandomModel.below
#print axioms IU1082.RandomModel.directed
#print axioms IU1082.RandomModel.dominates
#print axioms IU1082.RandomModel.row_joins
#print axioms IU1082.RandomModel.meets
#print axioms IU1082.RandomModel.generic
#print axioms IU1082.RandomModel.ground_subset
#print axioms IU1082.observation_apply
#print axioms IU1082.measurable_observation
#print axioms IU1082.observation_fibres
#print axioms IU1082.nat_omega
#print axioms IU1082.omega_eq_nat_range
#print axioms IU1082.Counted.collapse_mem
#print axioms IU1082.Counted.bits_true
#print axioms IU1082.Counted.marked_iff
#print axioms IU1082.Counted.edge_iff
#print axioms IU1082.Counted.bits_wf
#print axioms IU1082.Counted.collapse_eq
#print axioms IU1082.Counted.collapsed_enumerates
#print axioms IU1082.Counted.RecursionGraph.absolute
#print axioms IU1082.Counted.RecursionGraph.eq
#print axioms IU1082.Counted.relationIndices_eq
#print axioms IU1082.Counted.transfer
#print axioms IU1082.RandomOrdinal.decide_dense
#print axioms IU1082.RandomOrdinal.majority_compatible
#print axioms IU1082.RandomOrdinal.assigned_unique
#print axioms IU1082.RandomOrdinal.mem_assignments
#print axioms IU1082.RandomOrdinal.mem_val_iff
#print axioms IU1082.RandomOrdinal.Formula.test_iff
#print axioms IU1082.RandomOrdinal.Formula.other_iff
#print axioms IU1082.RandomOrdinal.Formula.clear_iff
#print axioms IU1082.RandomOrdinal.Formula.decision_iff
#print axioms IU1082.RandomOrdinal.Formula.entry_iff
#print axioms IU1082.OrdinalFragment.omega_mem
#print axioms IU1082.OrdinalFragment.decisions
#print axioms IU1082.OrdinalFragment.separation
#print axioms IU1082.RandomOrdinal.assigned_exists
#print axioms IU1082.RandomOrdinal.counted_ground
#print axioms IU1082.random_preserves_omegaOne
#print axioms IU1082.omegaOne_le
#print axioms IU1082.FirstUncountable.unique
#print axioms IU1082.omegaOne_rank_le
#print axioms IU1082.truth_of_models
#print axioms IU1082.evaluate_measurable
#print axioms IU1082.bit_positive
#print axioms IU1082.RandomModel.nat_condition
#print axioms IU1082.RandomModel.bits_hn
#print axioms IU1082.RandomModel.bits_val
#print axioms IU1082.RandomModel.eval_mem
#print axioms IU1082.RandomModel.self_mem
#print axioms IU1082.RandomModel.read_name
#print axioms IU1082.RandomModel.read_real
#print axioms IU1082.RandomModel.normalize
#print axioms IU1082.RandomModel.bank
#print axioms IU1082.RandomModel.realization
#print axioms IU1082.Code.exists_of_measurable
#print axioms IU1082.exists_evaluate
#print axioms IU1082.RandomModel.boolean_values
#print axioms IU1082.RandomModel.val_eq_borel
#print axioms IU1082.RandomModel.ext_eq_borel
#print axioms IU1082.RandomModel.E_borel
#print axioms IU1082.RandomModel.E_countable
#print axioms IU1082.RandomModel.E_equivalence
#print axioms IU1082.RandomRaw.raw
#print axioms IU1082.RandomRaw.positive
#print axioms IU1082.RandomRaw.ground
#print axioms IU1082.RandomRaw.all
#print axioms IU1082.RandomRaw.order_iff
#print axioms IU1082.RandomRaw.order_trans
#print axioms IU1082.RandomRaw.mem_pool
#print axioms IU1082.RandomRaw.pool_total
#print axioms IU1082.RandomFragment.base
#print axioms IU1082.RandomFragment.nat_mem
#print axioms IU1082.RandomFragment.meet_mem
#print axioms IU1082.RandomFragment.empty_mem
#print axioms IU1082.RandomFragment.check_mem
#print axioms IU1082.RandomFragment.restrict_mem
#print axioms IU1082.RandomFragment.candidate_iff
#print axioms IU1082.RandomFragment.decode
#print axioms IU1082.RandomFragment.choose
#print axioms IU1082.RandomFragment.stage_labels
#print axioms IU1082.RandomModel.carrier_eq
#print axioms IU1082.RandomModel.order_eq
#print axioms IU1082.RandomModel.unique
#print axioms IU1082.RandomModel.eq_stage
#print axioms IU1082.mem_moveName
#print axioms IU1082.tagGraph_iff
#print axioms IU1082.moveName_eq
#print axioms IU1082.moveName_mem
#print axioms IU1082.moveName_hereditary
#print axioms IU1082.val_moveName
#print axioms IU1082.extension_subset_move
#print axioms IU1082.Code.denote_pullBit
#print axioms IU1082.SyntaxRecursion.exact
#print axioms IU1082.PullbackClosure.substitute
#print axioms IU1082.PullbackClosure.code_pull
#print axioms IU1082.PullbackClosure.random_image
#print axioms IU1082.PullbackClosure.condition_pull
#print axioms IU1082.PullbackClosure.subextension
#print axioms IU1082.PullbackClosure.same_extension
#print axioms IU1082.PullbackClosure.random_iff
#print axioms IU1082.PullbackClosure.invariant
#print axioms IU1082.polarities_real
#print axioms IU1082.continuous_physicalMask
#print axioms IU1082.recursive_mask_bits
#print axioms IU1082.child_coordinate
#print axioms IU1082.child_effective
#print axioms IU1082.Symmetry.shift_graphs
#print axioms IU1082.Symmetry.reindex_coded
#print axioms IU1082.Symmetry.mask_tape
#print axioms IU1082.Symmetry.mask_coded
#print axioms IU1082.Symmetry.child
#print axioms IU1082.Symmetry.mask
#print axioms IU1082.Square.encode_injective
#print axioms IU1082.Square.mem_subset
#print axioms IU1082.Square.mem_reals
#print axioms IU1082.Square.mem_trace
#print axioms IU1082.TraceGraph.agree
#print axioms IU1082.TraceFragment.evaluate
#print axioms IU1082.FiniteFragment.finiteCases
#print axioms IU1082.FiniteFragment.boolean
#print axioms IU1082.FiniteFragment.iterate
#print axioms IU1082.FiniteFragment.strip
#print axioms IU1082.FiniteFragment.cons
#print axioms IU1082.FiniteFragment.taggedRecord
#print axioms IU1082.FiniteFragment.child
#print axioms IU1082.FiniteFragment.itinerary
#print axioms IU1082.FiniteFragment.total
#print axioms IU1082.Weak.same
#print axioms IU1082.success_graph
#print axioms IU1082.success_measurable
#print axioms IU1082.success_ae
#print axioms IU1082.read_one
#print axioms IU1082.reals_countable
#print axioms IU1082.countable_intersection
#print axioms IU1082.read_source
#print axioms IU1082.SourceInclusion.witness
#print axioms IU1082.omission
#print axioms IU1082.reading_reals
#print axioms IU1082.omitted_real
#print axioms IU1082.preserves
#print axioms IU1082.ordinal_obstruction
#print axioms IU1082.printed_10_8_2
#print axioms IU1082.CTM.fragment
#print axioms IU1082.CTM.extension_unique
#print axioms IU1082.CTM.real_name
#print axioms IU1082.CTM.related_readout
#print axioms IU1082.section_10_8_2
#print axioms IU1082.source_reals
#print axioms IU1082.no_weak_reduction
#print axioms IU1082.omega_one_inequality
