import IU1643Result

open InvariantsUniversality.FixedMoving

#check fixed_and_moving_outputs_syntax
#check gch_and_hechler
#check FOL.zfc_nonprovability
#check FOL.no_uncountable_moving_to_fixed
#check FOL.lmsw_nonprovability
#check FOL.sound
#check FOL.sat_zfc
#check FOL.sat_comparison
#check FOL.interpretation
#check Iteration.generic_real
#check Iteration.ccc
#check Iteration.size_order
#check Iteration.power_bound
#check Iteration.forces_large_b
#check Iteration.world_model
#check Iteration.ground_with
#check Iteration.checked_fragment
#check Iteration.atomic_truth
#check Iteration.extension_graphs
#check Iteration.from_ground_graph
#check Iteration.proper_extension
#check Iteration.extension_cardinals
#check Iteration.extension_powers
#check Iteration.extension_bounds
#check Iteration.proper_hechler
#print FOL.comparison
#print FOL.universal
#print FOL.infiniteSet
#print FOL.uncountableComparison
#print FOL.gchSentence
#print FOL.GroundTheory
#print Iteration.GCH
#print Iteration.HechlerPair
#print Iteration.ExtensionCardinals
#print Iteration.ExtensionPowers
#print Iteration.ExtensionBounds
#print Iteration.ExtensionZFC
#print Iteration.Model
#check countable_witness
#check beth_omega_witness
#check omega_rectangle
#check gch_case
#check hechler_case
#check InvariantsUniversality.MissingColors.missing_colors_gt
#check InvariantsUniversality.UnequalAxes.unequal_axes_marked
#check InvariantsUniversality.Chapter18.printed_endTable_decoder_iff_small

#print axioms InvariantsUniversality.FixedMoving.FOL.valAt_eq
#print axioms InvariantsUniversality.FixedMoving.FOL.ev_sub
#print axioms InvariantsUniversality.FixedMoving.FOL.env_under
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_sub
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_inst
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_neg
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_both
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_either
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_iff
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_ex
#print axioms InvariantsUniversality.FixedMoving.FOL.sound
#print axioms InvariantsUniversality.FixedMoving.FOL.read_graph
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_functionalAt
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_zfc
#print axioms InvariantsUniversality.FixedMoving.FOL.consistent
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_infinite
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_universal
#print axioms InvariantsUniversality.FixedMoving.FOL.sat_comparison
#print axioms InvariantsUniversality.FixedMoving.FOL.read_unary
#print axioms InvariantsUniversality.FixedMoving.FOL.read_binary
#print axioms InvariantsUniversality.FixedMoving.FOL.unary_endo
#print axioms InvariantsUniversality.FixedMoving.FOL.binary_closed
#print axioms InvariantsUniversality.FixedMoving.FOL.inj_code
#print axioms InvariantsUniversality.FixedMoving.FOL.inf_carrier
#print axioms InvariantsUniversality.FixedMoving.FOL.fixed_iff
#print axioms InvariantsUniversality.FixedMoving.FOL.moving_iff
#print axioms InvariantsUniversality.FixedMoving.FOL.decode
#print axioms InvariantsUniversality.FixedMoving.FOL.interpretation
#print axioms InvariantsUniversality.FixedMoving.FOL.consequence
#print axioms InvariantsUniversality.FixedMoving.FOL.zfc_nonprovability
#print axioms InvariantsUniversality.FixedMoving.Iteration.ext_iff
#print axioms InvariantsUniversality.FixedMoving.Iteration.refl
#print axioms InvariantsUniversality.FixedMoving.Iteration.restrict
#print axioms InvariantsUniversality.FixedMoving.Iteration.trans
#print axioms InvariantsUniversality.FixedMoving.Iteration.same
#print axioms InvariantsUniversality.FixedMoving.Iteration.move_zero
#print axioms InvariantsUniversality.FixedMoving.Iteration.refine_at
#print axioms InvariantsUniversality.FixedMoving.Iteration.promise
#print axioms InvariantsUniversality.FixedMoving.Iteration.read_mono
#print axioms InvariantsUniversality.FixedMoving.Iteration.decide_many
#print axioms InvariantsUniversality.FixedMoving.Iteration.splice
#print axioms InvariantsUniversality.FixedMoving.Iteration.longer
#print axioms InvariantsUniversality.FixedMoving.Iteration.generic_real
#print axioms InvariantsUniversality.FixedMoving.Iteration.amalgamate
#print axioms InvariantsUniversality.FixedMoving.Iteration.stem_count
#print axioms InvariantsUniversality.FixedMoving.Iteration.ccc
#print axioms InvariantsUniversality.FixedMoving.Iteration.thin
#print axioms InvariantsUniversality.FixedMoving.Iteration.nice
#print axioms InvariantsUniversality.FixedMoving.Iteration.nice_function
#print axioms InvariantsUniversality.FixedMoving.Iteration.nice_real
#print axioms InvariantsUniversality.FixedMoving.Iteration.countable_range
#print axioms InvariantsUniversality.FixedMoving.Iteration.preserves
#print axioms InvariantsUniversality.FixedMoving.Iteration.size_order
#print axioms InvariantsUniversality.FixedMoving.Iteration.exp_bound
#print axioms InvariantsUniversality.FixedMoving.Iteration.exp_omega
#print axioms InvariantsUniversality.FixedMoving.Iteration.size_line
#print axioms InvariantsUniversality.FixedMoving.Iteration.power_bound
#print axioms InvariantsUniversality.FixedMoving.Iteration.bookkeeping
#print axioms InvariantsUniversality.FixedMoving.Iteration.bounded
#print axioms InvariantsUniversality.FixedMoving.Iteration.read_below
#print axioms InvariantsUniversality.FixedMoving.Iteration.valid_below
#print axioms InvariantsUniversality.FixedMoving.Iteration.dominates_above
#print axioms InvariantsUniversality.FixedMoving.Iteration.forces_large_b
#print axioms InvariantsUniversality.FixedMoving.FOL.injection_iff
#print axioms InvariantsUniversality.FixedMoving.FOL.card_inf
#print axioms InvariantsUniversality.FixedMoving.FOL.ground_truth
#print axioms InvariantsUniversality.FixedMoving.FOL.ground_satisfies
#print axioms InvariantsUniversality.FixedMoving.FOL.ground_consistent
#print axioms InvariantsUniversality.FixedMoving.FOL.elementary_of_closed
#print axioms InvariantsUniversality.FixedMoving.FOL.hull
#print axioms InvariantsUniversality.FixedMoving.FOL.countable_elementary
#print axioms InvariantsUniversality.FixedMoving.FOL.ground_model
#print axioms InvariantsUniversality.FixedMoving.Iteration.decode_encode
#print axioms InvariantsUniversality.FixedMoving.Iteration.mem_codes
#print axioms InvariantsUniversality.FixedMoving.Iteration.mem_order
#print axioms InvariantsUniversality.FixedMoving.Iteration.selected
#print axioms InvariantsUniversality.FixedMoving.Iteration.pick_closed
#print axioms InvariantsUniversality.FixedMoving.Iteration.generic_exists
#print axioms InvariantsUniversality.FixedMoving.Iteration.Ground.meets
#print axioms InvariantsUniversality.FixedMoving.Iteration.ground_with
#print axioms InvariantsUniversality.FixedMoving.Iteration.agreement
#print axioms InvariantsUniversality.FixedMoving.Iteration.evaluation
#print axioms InvariantsUniversality.FixedMoving.Iteration.realized_domination
#print axioms InvariantsUniversality.FixedMoving.Iteration.small_realRule
#print axioms InvariantsUniversality.FixedMoving.Iteration.trace_domination
#print axioms InvariantsUniversality.FixedMoving.Iteration.infiniteL
#print axioms InvariantsUniversality.FixedMoving.Iteration.jump
#print axioms InvariantsUniversality.FixedMoving.Iteration.smallH
#print axioms InvariantsUniversality.FixedMoving.Iteration.constant
#print axioms InvariantsUniversality.FixedMoving.Iteration.lookup_index
#print axioms InvariantsUniversality.FixedMoving.Iteration.membership
#print axioms InvariantsUniversality.FixedMoving.Iteration.small_powerRule
#print axioms InvariantsUniversality.FixedMoving.Iteration.trace_powers
#print axioms InvariantsUniversality.FixedMoving.Iteration.small_rawRule
#print axioms InvariantsUniversality.FixedMoving.Iteration.on_holds
#print axioms InvariantsUniversality.FixedMoving.Iteration.pair_in
#print axioms InvariantsUniversality.FixedMoving.Iteration.raw_evaluation
#print axioms InvariantsUniversality.FixedMoving.Iteration.all_families
#print axioms InvariantsUniversality.FixedMoving.Iteration.all_subsets
#print axioms InvariantsUniversality.FixedMoving.Iteration.resolve_dense
#print axioms InvariantsUniversality.FixedMoving.Iteration.missing
#print axioms InvariantsUniversality.FixedMoving.Iteration.small_mapRule
#print axioms InvariantsUniversality.FixedMoving.Iteration.all_maps
#print axioms InvariantsUniversality.FixedMoving.Iteration.mem_π
#print axioms InvariantsUniversality.FixedMoving.Iteration.ext_M
#print axioms InvariantsUniversality.FixedMoving.Iteration.π_inj
#print axioms InvariantsUniversality.FixedMoving.Iteration.π_mem
#print axioms InvariantsUniversality.FixedMoving.Iteration.π_empty
#print axioms InvariantsUniversality.FixedMoving.Iteration.π_insert
#print axioms InvariantsUniversality.FixedMoving.Iteration.π_pair
#print axioms InvariantsUniversality.FixedMoving.Iteration.mem_world
#print axioms InvariantsUniversality.FixedMoving.Iteration.π_world
#print axioms InvariantsUniversality.FixedMoving.Iteration.world_down
#print axioms InvariantsUniversality.FixedMoving.Iteration.components
#print axioms InvariantsUniversality.FixedMoving.Iteration.represent
#print axioms InvariantsUniversality.FixedMoving.Iteration.order_iff
#print axioms InvariantsUniversality.FixedMoving.Iteration.filter_iff
#print axioms InvariantsUniversality.FixedMoving.Iteration.genericM
#print axioms InvariantsUniversality.FixedMoving.Iteration.transitive_extension
#print axioms InvariantsUniversality.FixedMoving.Iteration.term_val
#print axioms InvariantsUniversality.FixedMoving.Iteration.weaken
#print axioms InvariantsUniversality.FixedMoving.Iteration.ambient_iff
#print axioms InvariantsUniversality.FixedMoving.Iteration.term_closed
#print axioms InvariantsUniversality.FixedMoving.Iteration.term_image
#print axioms InvariantsUniversality.FixedMoving.Iteration.truth_image
#print axioms InvariantsUniversality.FixedMoving.Iteration.transfer
#print axioms InvariantsUniversality.FixedMoving.Iteration.replace
#print axioms InvariantsUniversality.FixedMoving.Iteration.sepV
#print axioms InvariantsUniversality.FixedMoving.Iteration.clauses
#print axioms InvariantsUniversality.FixedMoving.Iteration.checked_fragment
#print axioms InvariantsUniversality.FixedMoving.Iteration.ground_in_extension
#print axioms InvariantsUniversality.FixedMoving.Iteration.generic_in_extension
#print axioms InvariantsUniversality.FixedMoving.Iteration.atomic_truth
#print axioms InvariantsUniversality.FixedMoving.Iteration.row_separation
#print axioms InvariantsUniversality.FixedMoving.Iteration.ground_rows
#print axioms InvariantsUniversality.FixedMoving.Iteration.extension_graphs
#print axioms InvariantsUniversality.FixedMoving.Iteration.back_separation
#print axioms InvariantsUniversality.FixedMoving.Iteration.realize_table
#print axioms InvariantsUniversality.FixedMoving.Iteration.from_ground_graph
#print axioms InvariantsUniversality.FixedMoving.Iteration.holds_digit
#print axioms InvariantsUniversality.FixedMoving.Iteration.holds_catalog
#print axioms InvariantsUniversality.FixedMoving.Iteration.extra_small
#print axioms InvariantsUniversality.FixedMoving.Iteration.domains
#print axioms InvariantsUniversality.FixedMoving.Iteration.extension_bounds
#print axioms InvariantsUniversality.FixedMoving.Iteration.extension_powers
#print axioms InvariantsUniversality.FixedMoving.Iteration.extension_cardinals
#print axioms InvariantsUniversality.FixedMoving.Iteration.combined_small
#print axioms InvariantsUniversality.FixedMoving.Iteration.hechler_realization
#print axioms InvariantsUniversality.FixedMoving.Iteration.pre_π
#print axioms InvariantsUniversality.FixedMoving.Iteration.value_π
#print axioms InvariantsUniversality.FixedMoving.Iteration.truth_π
#print axioms InvariantsUniversality.FixedMoving.Iteration.world_model
#print axioms InvariantsUniversality.FixedMoving.Iteration.world_countable
#print axioms InvariantsUniversality.FixedMoving.Iteration.extension_countable
#print axioms InvariantsUniversality.FixedMoving.Iteration.split_condition
#print axioms InvariantsUniversality.FixedMoving.Iteration.trace_split
#print axioms InvariantsUniversality.FixedMoving.Iteration.difference
#print axioms InvariantsUniversality.FixedMoving.Iteration.proper_extension
#print axioms InvariantsUniversality.FixedMoving.FOL.carrier_card
#print axioms InvariantsUniversality.FixedMoving.FOL.uncountable_sat
#print axioms InvariantsUniversality.FixedMoving.FOL.uncountable_consequence
#print axioms InvariantsUniversality.FixedMoving.FOL.no_uncountable_moving_to_fixed
#print axioms InvariantsUniversality.FixedMoving.FOL.lmsw_nonprovability
#print axioms InvariantsUniversality.FixedMoving.Iteration.proper_hechler
#print axioms InvariantsUniversality.FixedMoving.gch_and_hechler
#print axioms InvariantsUniversality.FixedMoving.fixed_and_moving_outputs_syntax
#print axioms InvariantsUniversality.MissingColors.missing_colors_gt
#print axioms InvariantsUniversality.UnequalAxes.unequal_axes_marked
#print axioms InvariantsUniversality.OmittedGraph.exists_omitted_square_table
#print axioms InvariantsUniversality.OmittedGraph.exists_unbounded_singular_square_rank
#print axioms InvariantsUniversality.Chapter18.printed_endTable_decoder_iff_small
#print axioms InvariantsUniversality.Chapter18.printed_omega_bounding_number_agrees
#print axioms InvariantsUniversality.FixedMoving.separate_of_common
#print axioms InvariantsUniversality.FixedMoving.common_iff_separate
#print axioms InvariantsUniversality.FixedMoving.countable_common_label
#print axioms InvariantsUniversality.FixedMoving.countable_sierpinski
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.Word.tape_prefix
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.Word.card_lt
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.eval_raise
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.stages_nonempty
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.birth_mem
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.birth_le
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.record_bound
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.agreement
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.history_injective
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.agree_of_term
#print axioms InvariantsUniversality.FixedMoving.StageAlgebra.history_product
#print axioms InvariantsUniversality.FixedMoving.singular_model
#print axioms InvariantsUniversality.FixedMoving.continuum_le_model
#print axioms InvariantsUniversality.FixedMoving.model_of_sierpinski
#print axioms InvariantsUniversality.FixedMoving.singular_square
#print axioms InvariantsUniversality.FixedMoving.beth_omega_witness
#print axioms InvariantsUniversality.FixedMoving.countable_witness
#print axioms InvariantsUniversality.FixedMoving.lmsw_uncountable
#print axioms InvariantsUniversality.FixedMoving.comparisons
#print axioms InvariantsUniversality.FixedMoving.from_indexed
#print axioms InvariantsUniversality.FixedMoving.to_indexed
#print axioms InvariantsUniversality.FixedMoving.literal_list
#print axioms InvariantsUniversality.FixedMoving.unlift_rows
#print axioms InvariantsUniversality.FixedMoving.radius_list_lower
#print axioms InvariantsUniversality.FixedMoving.indexed_pair
#print axioms InvariantsUniversality.FixedMoving.rectangle_size
#print axioms InvariantsUniversality.FixedMoving.omega_rectangle
#print axioms InvariantsUniversality.FixedMoving.strong_limit_of_power_bounds
#print axioms InvariantsUniversality.FixedMoving.gch_case
#print axioms InvariantsUniversality.FixedMoving.large_b_of_stages
#print axioms InvariantsUniversality.FixedMoving.hechler_case
#print axioms InvariantsUniversality.FixedMoving.fixed_and_moving_outputs
#print axioms IUActualGroundForcing.atomic_mem_iff
#print axioms IUActualGroundForcing.checkGraph
#print axioms IUActualGroundForcing.checkName_mem
#print axioms IUActualGroundForcing.hereditary_checkName
#print axioms IUActualGroundForcing.val_checkName
#print axioms IUActualGroundForcing.mem_extension
#print axioms IUActualGroundForcing.extension_transitive
#print axioms IUActualGroundForcing.val_genericName
#print axioms IUActualGroundForcing.ModelsGround.decisionFragment
#print axioms IUActualGroundForcing.Membership.realize_iff
#print axioms IUActualGroundForcing.DecisionFormula.member_iff
