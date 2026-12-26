import IU1643DResult

open InvariantsUniversality.FixedMoving

#check fixed_and_moving_outputs_same_models
#check fixed_and_moving_outputs_zfc
#check Decoder.same_model
#check Decoder.chosen_certified
#check Decoder.two_zfc_models
#check Decoder.paired_truth
#check Decoder.decoder_seed
#check Decoder.compile_names
#check Decoder.ground_truth
#check Decoder.ambient_minimum
#check Decoder.extension_large
#check Decoder.ground_not_large
#check Decoder.cardinal_profile
#check Decoder.indexed_list
#check Decoder.indexed_readback
#check Decoder.unit_minimum
#check Decoder.host_eval
#check Decoder.minimum_eval
#check Decoder.bound_eval
#check fixed_and_moving_outputs_syntax
#check gch_and_hechler
#check fixed_and_moving_outputs
#check FOL.zfc_nonprovability
#check FOL.lmsw_nonprovability
#check FOL.no_uncountable_moving_to_fixed
#check Iteration.ccc
#check Iteration.size_order
#check Iteration.forces_large_b
#check Iteration.extension_graphs
#check Iteration.hechler_realization
#check Iteration.world_model
#check Iteration.proper_hechler
#check Iteration.ExtensionZFC
#check countable_witness
#check beth_omega_witness
#check omega_rectangle
#check gch_case
#check hechler_case
#check to_indexed
#check from_indexed
#check radius_list_lower
#check InvariantsUniversality.MissingColors.missing_colors_gt
#check InvariantsUniversality.UnequalAxes.unequal_axes_marked
#check InvariantsUniversality.Chapter18.printed_endTable_decoder_iff_small
#print Printed1643
#print Uncountable1643
#print Iteration.ExtensionZFC
#print Iteration.Model
#print Iteration.GCH
#print Iteration.HechlerPair
#print FOL.GroundTheory
#print FOL.comparison
#print RectangleSize
#print Decoder.chosen
#print Decoder.Certified
#print Decoder.Run
#print Decoder.Decoded
#print Decoder.Negative
#print Decoder.Positive
#print Decoder.Profile
#print Decoder.SmallCuts
#print Decoder.Catalog
#print Decoder.FamilyOf
#print Decoder.LargeB
#print Decoder.Universal
#print Decoder.Receives
#print Decoder.Represents
#print Decoder.MapOn
#print Decoder.Minimum
#print Decoder.CoversAt
#print Decoder.Listing
#print Decoder.IndexedMinimum
#print Decoder.IndexedReads
#print Decoder.Single
#print Decoder.axis
#print Decoder.actualAxes
#print Decoder.groundQ
#print Decoder.unitQ

#print axioms InvariantsUniversality.FixedMoving.Decoder.Fn
#print axioms InvariantsUniversality.FixedMoving.Decoder.Above
#print axioms InvariantsUniversality.FixedMoving.Decoder.Resolved
#print axioms InvariantsUniversality.FixedMoving.Decoder.resolution
#print axioms InvariantsUniversality.FixedMoving.Decoder.resolve
#print axioms InvariantsUniversality.FixedMoving.Decoder.resolved
#print axioms InvariantsUniversality.FixedMoving.Decoder.κ₀
#print axioms InvariantsUniversality.FixedMoving.Decoder.K
#print axioms InvariantsUniversality.FixedMoving.Decoder.Grid
#print axioms InvariantsUniversality.FixedMoving.Decoder.Guest
#print axioms InvariantsUniversality.FixedMoving.Decoder.scale
#print axioms InvariantsUniversality.FixedMoving.Decoder.enumeration
#print axioms InvariantsUniversality.FixedMoving.Decoder.level
#print axioms InvariantsUniversality.FixedMoving.Decoder.level_le
#print axioms InvariantsUniversality.FixedMoving.Decoder.DataAt
#print axioms InvariantsUniversality.FixedMoving.Decoder.Slot
#print axioms InvariantsUniversality.FixedMoving.Decoder.grid_small
#print axioms InvariantsUniversality.FixedMoving.Decoder.data_small
#print axioms InvariantsUniversality.FixedMoving.Decoder.packing
#print axioms InvariantsUniversality.FixedMoving.Decoder.slice
#print axioms InvariantsUniversality.FixedMoving.Decoder.tag
#print axioms InvariantsUniversality.FixedMoving.Decoder.shared
#print axioms InvariantsUniversality.FixedMoving.Decoder.ranks
#print axioms InvariantsUniversality.FixedMoving.Decoder.initial_bound
#print axioms InvariantsUniversality.FixedMoving.Decoder.Stable
#print axioms InvariantsUniversality.FixedMoving.Decoder.stable_dense
#print axioms InvariantsUniversality.FixedMoving.Decoder.two_bounds
#print axioms InvariantsUniversality.FixedMoving.Decoder.transform
#print axioms InvariantsUniversality.FixedMoving.Decoder.a₀
#print axioms InvariantsUniversality.FixedMoving.Decoder.k₀
#print axioms InvariantsUniversality.FixedMoving.Decoder.Candidate
#print axioms InvariantsUniversality.FixedMoving.Decoder.Host
#print axioms InvariantsUniversality.FixedMoving.Decoder.Matches
#print axioms InvariantsUniversality.FixedMoving.Decoder.compile_names
#print axioms InvariantsUniversality.FixedMoving.Decoder.Part
#print axioms InvariantsUniversality.FixedMoving.Decoder.axis
#print axioms InvariantsUniversality.FixedMoving.Decoder.node
#print axioms InvariantsUniversality.FixedMoving.Decoder.tensor
#print axioms InvariantsUniversality.FixedMoving.Decoder.spanV
#print axioms InvariantsUniversality.FixedMoving.Decoder.node_axis
#print axioms InvariantsUniversality.FixedMoving.Decoder.lift_axis
#print axioms InvariantsUniversality.FixedMoving.Decoder.span_mem
#print axioms InvariantsUniversality.FixedMoving.Decoder.app_closed
#print axioms InvariantsUniversality.FixedMoving.Decoder.lookup_closed
#print axioms InvariantsUniversality.FixedMoving.Decoder.intersection
#print axioms InvariantsUniversality.FixedMoving.Decoder.old_witness
#print axioms InvariantsUniversality.FixedMoving.Decoder.MapOn
#print axioms InvariantsUniversality.FixedMoving.Decoder.read_map
#print axioms InvariantsUniversality.FixedMoving.Decoder.same_value
#print axioms InvariantsUniversality.FixedMoving.Decoder.Evaluates
#print axioms InvariantsUniversality.FixedMoving.Decoder.unique_name
#print axioms InvariantsUniversality.FixedMoving.Decoder.extension_relation
#print axioms InvariantsUniversality.FixedMoving.Decoder.table
#print axioms InvariantsUniversality.FixedMoving.Decoder.holds_table
#print axioms InvariantsUniversality.FixedMoving.Decoder.answers
#print axioms InvariantsUniversality.FixedMoving.Decoder.queries
#print axioms InvariantsUniversality.FixedMoving.Decoder.name_witness
#print axioms InvariantsUniversality.FixedMoving.Decoder.actual_function
#print axioms InvariantsUniversality.FixedMoving.Decoder.window
#print axioms InvariantsUniversality.FixedMoving.Decoder.Index
#print axioms InvariantsUniversality.FixedMoving.Decoder.indexMap
#print axioms InvariantsUniversality.FixedMoving.Decoder.Restricted
#print axioms InvariantsUniversality.FixedMoving.Decoder.restrict_guest
#print axioms InvariantsUniversality.FixedMoving.Decoder.normalize
#print axioms InvariantsUniversality.FixedMoving.Decoder.interpreted
#print axioms InvariantsUniversality.FixedMoving.Decoder.support
#print axioms InvariantsUniversality.FixedMoving.Decoder.small_support
#print axioms InvariantsUniversality.FixedMoving.Decoder.support_mem
#print axioms InvariantsUniversality.FixedMoving.Decoder.realize_family
#print axioms InvariantsUniversality.FixedMoving.Decoder.product_axis
#print axioms InvariantsUniversality.FixedMoving.Decoder.cell
#print axioms InvariantsUniversality.FixedMoving.Decoder.Represents
#print axioms InvariantsUniversality.FixedMoving.Decoder.Receives
#print axioms InvariantsUniversality.FixedMoving.Decoder.Universal
#print axioms InvariantsUniversality.FixedMoving.Decoder.rows
#print axioms InvariantsUniversality.FixedMoving.Decoder.cols
#print axioms InvariantsUniversality.FixedMoving.Decoder.colors
#print axioms InvariantsUniversality.FixedMoving.Decoder.gi
#print axioms InvariantsUniversality.FixedMoving.Decoder.di
#print axioms InvariantsUniversality.FixedMoving.Decoder.axis_entry
#print axioms InvariantsUniversality.FixedMoving.Decoder.simultaneous
#print axioms InvariantsUniversality.FixedMoving.Decoder.realizes_equations
#print axioms InvariantsUniversality.FixedMoving.Decoder.GuestId
#print axioms InvariantsUniversality.FixedMoving.Decoder.codeId
#print axioms InvariantsUniversality.FixedMoving.Decoder.target
#print axioms InvariantsUniversality.FixedMoving.Decoder.decoder_seed
#print axioms InvariantsUniversality.FixedMoving.Decoder.Axes
#print axioms InvariantsUniversality.FixedMoving.Decoder.Rect
#print axioms InvariantsUniversality.FixedMoving.Decoder.Every
#print axioms InvariantsUniversality.FixedMoving.Decoder.SomeIn
#print axioms InvariantsUniversality.FixedMoving.Decoder.BMap
#print axioms InvariantsUniversality.FixedMoving.Decoder.bounded_map
#print axioms InvariantsUniversality.FixedMoving.Decoder.Equation
#print axioms InvariantsUniversality.FixedMoving.Decoder.ReadsAt
#print axioms InvariantsUniversality.FixedMoving.Decoder.Single
#print axioms InvariantsUniversality.FixedMoving.Decoder.Listing
#print axioms InvariantsUniversality.FixedMoving.Decoder.CoversAt
#print axioms InvariantsUniversality.FixedMoving.Decoder.Injection
#print axioms InvariantsUniversality.FixedMoving.Decoder.Minimum
#print axioms InvariantsUniversality.FixedMoving.Decoder.single_of_host
#print axioms InvariantsUniversality.FixedMoving.Decoder.host_of_single
#print axioms InvariantsUniversality.FixedMoving.Decoder.arrow
#print axioms InvariantsUniversality.FixedMoving.Decoder.substitution
#print axioms InvariantsUniversality.FixedMoving.Decoder.oneHost
#print axioms InvariantsUniversality.FixedMoving.Decoder.family
#print axioms InvariantsUniversality.FixedMoving.Decoder.cover
#print axioms InvariantsUniversality.FixedMoving.Decoder.embeds
#print axioms InvariantsUniversality.FixedMoving.Decoder.least
#print axioms InvariantsUniversality.FixedMoving.Decoder.hostFormula
#print axioms InvariantsUniversality.FixedMoving.Decoder.minimumFormula
#print axioms InvariantsUniversality.FixedMoving.Decoder.testFormula
#print axioms InvariantsUniversality.FixedMoving.Decoder.parameters
#print axioms InvariantsUniversality.FixedMoving.Decoder.scope_ok
#print axioms InvariantsUniversality.FixedMoving.Decoder.host_eval
#print axioms InvariantsUniversality.FixedMoving.Decoder.minimum_eval
#print axioms InvariantsUniversality.FixedMoving.Decoder.test_eval
#print axioms InvariantsUniversality.FixedMoving.Decoder.host_ambient
#print axioms InvariantsUniversality.FixedMoving.Decoder.minimum_ambient
#print axioms InvariantsUniversality.FixedMoving.Decoder.test_ambient
#print axioms InvariantsUniversality.FixedMoving.Decoder.writeFn
#print axioms InvariantsUniversality.FixedMoving.Decoder.write_mem
#print axioms InvariantsUniversality.FixedMoving.Decoder.write_map
#print axioms InvariantsUniversality.FixedMoving.Decoder.read_fn
#print axioms InvariantsUniversality.FixedMoving.Decoder.tensor_range
#print axioms InvariantsUniversality.FixedMoving.Decoder.baseAxes
#print axioms InvariantsUniversality.FixedMoving.Decoder.writeGuest
#print axioms InvariantsUniversality.FixedMoving.Decoder.writeHost
#print axioms InvariantsUniversality.FixedMoving.Decoder.guest_map
#print axioms InvariantsUniversality.FixedMoving.Decoder.host_map
#print axioms InvariantsUniversality.FixedMoving.Decoder.read_guest
#print axioms InvariantsUniversality.FixedMoving.Decoder.read_host
#print axioms InvariantsUniversality.FixedMoving.Decoder.raw_equation
#print axioms InvariantsUniversality.FixedMoving.Decoder.ambient_single
#print axioms InvariantsUniversality.FixedMoving.Decoder.writeList
#print axioms InvariantsUniversality.FixedMoving.Decoder.list_at
#print axioms InvariantsUniversality.FixedMoving.Decoder.list_bounds
#print axioms InvariantsUniversality.FixedMoving.Decoder.from_list
#print axioms InvariantsUniversality.FixedMoving.Decoder.to_list
#print axioms InvariantsUniversality.FixedMoving.Decoder.elements
#print axioms InvariantsUniversality.FixedMoving.Decoder.enumerates
#print axioms InvariantsUniversality.FixedMoving.Decoder.enumerate_self
#print axioms InvariantsUniversality.FixedMoving.Decoder.card_injection
#print axioms InvariantsUniversality.FixedMoving.Decoder.ambient_minimum
#print axioms InvariantsUniversality.FixedMoving.Decoder.actualAxes
#print axioms InvariantsUniversality.FixedMoving.Decoder.groundQ
#print axioms InvariantsUniversality.FixedMoving.Decoder.test
#print axioms InvariantsUniversality.FixedMoving.Decoder.groundData
#print axioms InvariantsUniversality.FixedMoving.Decoder.small_ground
#print axioms InvariantsUniversality.FixedMoving.Decoder.groundQ_card
#print axioms InvariantsUniversality.FixedMoving.Decoder.param_map
#print axioms InvariantsUniversality.FixedMoving.Decoder.powerForm
#print axioms InvariantsUniversality.FixedMoving.Decoder.power_truth
#print axioms InvariantsUniversality.FixedMoving.Decoder.ground_truth
#print axioms InvariantsUniversality.FixedMoving.Decoder.unitQ
#print axioms InvariantsUniversality.FixedMoving.Decoder.unitGraph
#print axioms InvariantsUniversality.FixedMoving.Decoder.ext_empty
#print axioms InvariantsUniversality.FixedMoving.Decoder.ext_two
#print axioms InvariantsUniversality.FixedMoving.Decoder.ext_one
#print axioms InvariantsUniversality.FixedMoving.Decoder.ext_unit
#print axioms InvariantsUniversality.FixedMoving.Decoder.unit_at
#print axioms InvariantsUniversality.FixedMoving.Decoder.unit_minimum
#print axioms InvariantsUniversality.FixedMoving.Decoder.single_from_unit
#print axioms InvariantsUniversality.FixedMoving.Decoder.recAt
#print axioms InvariantsUniversality.FixedMoving.Decoder.FamilyOf
#print axioms InvariantsUniversality.FixedMoving.Decoder.LargeB
#print axioms InvariantsUniversality.FixedMoving.Decoder.sequences
#print axioms InvariantsUniversality.FixedMoving.Decoder.majorant
#print axioms InvariantsUniversality.FixedMoving.Decoder.boundFormula
#print axioms InvariantsUniversality.FixedMoving.Decoder.bound_scope
#print axioms InvariantsUniversality.FixedMoving.Decoder.bound_eval
#print axioms InvariantsUniversality.FixedMoving.Decoder.bound_ambient
#print axioms InvariantsUniversality.FixedMoving.Decoder.natOrder
#print axioms InvariantsUniversality.FixedMoving.Decoder.num_order
#print axioms InvariantsUniversality.FixedMoving.Decoder.allRows
#print axioms InvariantsUniversality.FixedMoving.Decoder.allGraphs
#print axioms InvariantsUniversality.FixedMoving.Decoder.rec_all
#print axioms InvariantsUniversality.FixedMoving.Decoder.all_family
#print axioms InvariantsUniversality.FixedMoving.Decoder.ambient_not_large
#print axioms InvariantsUniversality.FixedMoving.Decoder.ground_not_large
#print axioms InvariantsUniversality.FixedMoving.Decoder.N
#print axioms InvariantsUniversality.FixedMoving.Decoder.refl_order
#print axioms InvariantsUniversality.FixedMoving.Decoder.real_projection
#print axioms InvariantsUniversality.FixedMoving.Decoder.read_row
#print axioms InvariantsUniversality.FixedMoving.Decoder.extension_large
#print axioms InvariantsUniversality.FixedMoving.Decoder.atSide
#print axioms InvariantsUniversality.FixedMoving.Decoder.IndexedReads
#print axioms InvariantsUniversality.FixedMoving.Decoder.two
#print axioms InvariantsUniversality.FixedMoving.Decoder.reads_iff
#print axioms InvariantsUniversality.FixedMoving.Decoder.IndexedCovers
#print axioms InvariantsUniversality.FixedMoving.Decoder.IndexedMinimum
#print axioms InvariantsUniversality.FixedMoving.Decoder.covers_iff
#print axioms InvariantsUniversality.FixedMoving.Decoder.indexed_minimum
#print axioms InvariantsUniversality.FixedMoving.Decoder.X
#print axioms InvariantsUniversality.FixedMoving.Decoder.decoderOf
#print axioms InvariantsUniversality.FixedMoving.Decoder.tableOf
#print axioms InvariantsUniversality.FixedMoving.Decoder.indexed_readback
#print axioms InvariantsUniversality.FixedMoving.Decoder.indexed_list
#print axioms InvariantsUniversality.FixedMoving.Decoder.sizeAt
#print axioms InvariantsUniversality.FixedMoving.Decoder.lower
#print axioms InvariantsUniversality.FixedMoving.Decoder.EmbedsIn
#print axioms InvariantsUniversality.FixedMoving.Decoder.NoSurj
#print axioms InvariantsUniversality.FixedMoving.Decoder.embForm
#print axioms InvariantsUniversality.FixedMoving.Decoder.embeds_in
#print axioms InvariantsUniversality.FixedMoving.Decoder.size_in
#print axioms InvariantsUniversality.FixedMoving.Decoder.no_surj
#print axioms InvariantsUniversality.FixedMoving.Decoder.catalog_level
#print axioms InvariantsUniversality.FixedMoving.Decoder.below_limit
#print axioms InvariantsUniversality.FixedMoving.Decoder.lower_jump
#print axioms InvariantsUniversality.FixedMoving.Decoder.lower_limit
#print axioms InvariantsUniversality.FixedMoving.Decoder.prefixMap
#print axioms InvariantsUniversality.FixedMoving.Decoder.segment
#print axioms InvariantsUniversality.FixedMoving.Decoder.cuts
#print axioms InvariantsUniversality.FixedMoving.Decoder.sorted
#print axioms InvariantsUniversality.FixedMoving.Decoder.at_sorted
#print axioms InvariantsUniversality.FixedMoving.Decoder.in_segment
#print axioms InvariantsUniversality.FixedMoving.Decoder.nodeOrd
#print axioms InvariantsUniversality.FixedMoving.Decoder.orderedBy
#print axioms InvariantsUniversality.FixedMoving.Decoder.collapsed_order
#print axioms InvariantsUniversality.FixedMoving.Decoder.wellordered
#print axioms InvariantsUniversality.FixedMoving.Decoder.SmallCuts
#print axioms InvariantsUniversality.FixedMoving.Decoder.cuts_in
#print axioms InvariantsUniversality.FixedMoving.Decoder.small_interval
#print axioms InvariantsUniversality.FixedMoving.Decoder.Catalog
#print axioms InvariantsUniversality.FixedMoving.Decoder.catForm
#print axioms InvariantsUniversality.FixedMoving.Decoder.cat_eval
#print axioms InvariantsUniversality.FixedMoving.Decoder.ambient_cat
#print axioms InvariantsUniversality.FixedMoving.Decoder.ground_cat
#print axioms InvariantsUniversality.FixedMoving.Decoder.extension_cat
#print axioms InvariantsUniversality.FixedMoving.Decoder.levels
#print axioms InvariantsUniversality.FixedMoving.Decoder.chartData
#print axioms InvariantsUniversality.FixedMoving.Decoder.small_charts
#print axioms InvariantsUniversality.FixedMoving.Decoder.Profile
#print axioms InvariantsUniversality.FixedMoving.Decoder.trace_levels
#print axioms InvariantsUniversality.FixedMoving.Decoder.cardinal_profile
#print axioms InvariantsUniversality.FixedMoving.Decoder.Decoded
#print axioms InvariantsUniversality.FixedMoving.Decoder.Negative
#print axioms InvariantsUniversality.FixedMoving.Decoder.Positive
#print axioms InvariantsUniversality.FixedMoving.Decoder.decode_truth
#print axioms InvariantsUniversality.FixedMoving.Decoder.paired_truth
#print axioms InvariantsUniversality.FixedMoving.Decoder.Run
#print axioms InvariantsUniversality.FixedMoving.Decoder.Certified
#print axioms InvariantsUniversality.FixedMoving.Decoder.same_model
#print axioms InvariantsUniversality.FixedMoving.Decoder.chosen
#print axioms InvariantsUniversality.FixedMoving.Decoder.chosen_certified
#print axioms InvariantsUniversality.FixedMoving.Decoder.two_zfc_models
#print axioms InvariantsUniversality.FixedMoving.Printed1643
#print axioms InvariantsUniversality.FixedMoving.Uncountable1643
#print axioms InvariantsUniversality.FixedMoving.fixed_and_moving_outputs_same_models
#print axioms InvariantsUniversality.FixedMoving.fixed_and_moving_outputs_zfc
#print axioms InvariantsUniversality.FixedMoving.fixed_and_moving_outputs_syntax
#print axioms InvariantsUniversality.FixedMoving.gch_and_hechler
#print axioms InvariantsUniversality.FixedMoving.fixed_and_moving_outputs
#print axioms InvariantsUniversality.FixedMoving.FOL.zfc_nonprovability
#print axioms InvariantsUniversality.FixedMoving.FOL.lmsw_nonprovability
#print axioms InvariantsUniversality.FixedMoving.FOL.no_uncountable_moving_to_fixed
#print axioms InvariantsUniversality.FixedMoving.Iteration.ccc
#print axioms InvariantsUniversality.FixedMoving.Iteration.size_order
#print axioms InvariantsUniversality.FixedMoving.Iteration.forces_large_b
#print axioms InvariantsUniversality.FixedMoving.Iteration.extension_graphs
#print axioms InvariantsUniversality.FixedMoving.Iteration.hechler_realization
#print axioms InvariantsUniversality.FixedMoving.Iteration.world_model
#print axioms InvariantsUniversality.FixedMoving.Iteration.proper_hechler
#print axioms InvariantsUniversality.FixedMoving.Iteration.ExtensionZFC
#print axioms InvariantsUniversality.FixedMoving.countable_witness
#print axioms InvariantsUniversality.FixedMoving.beth_omega_witness
#print axioms InvariantsUniversality.FixedMoving.omega_rectangle
#print axioms InvariantsUniversality.FixedMoving.gch_case
#print axioms InvariantsUniversality.FixedMoving.hechler_case
#print axioms InvariantsUniversality.FixedMoving.to_indexed
#print axioms InvariantsUniversality.FixedMoving.from_indexed
#print axioms InvariantsUniversality.FixedMoving.radius_list_lower
#print axioms InvariantsUniversality.MissingColors.missing_colors_gt
#print axioms InvariantsUniversality.UnequalAxes.unequal_axes_marked
#print axioms InvariantsUniversality.Chapter18.printed_endTable_decoder_iff_small
