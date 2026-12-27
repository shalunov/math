import PositiveProducts1796
import Lean

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000

#check IU1796.Ground.centers
#print axioms IU1796.Ground.centers
#check IU1796.Ground.enumerate
#print axioms IU1796.Ground.enumerate
#check IU1796.Ground.indexed_hull
#print axioms IU1796.Ground.indexed_hull
#check IU1796.Ground.restrict_graph
#print axioms IU1796.Ground.restrict_graph
#check IU1796.Ground.hull_group
#print axioms IU1796.Ground.hull_group
#check IU1796.Ground.inclusion
#print axioms IU1796.Ground.inclusion
#check IU1796.Ground.trace_exists
#print axioms IU1796.Ground.trace_exists
#check IU1796.Ground.meet
#print axioms IU1796.Ground.meet
#check IU1796.Ground.trace_open
#print axioms IU1796.Ground.trace_open
#check IU1796.Ground.trace_iff
#print axioms IU1796.Ground.trace_iff
#check IU1796.Ground.trace_group
#print axioms IU1796.Ground.trace_group
#check IU1796.Ground.trace_sections
#print axioms IU1796.Ground.trace_sections
#check IU1796.Ground.trace_refinement
#print axioms IU1796.Ground.trace_refinement
#check IU1796.Ground.trace_metric
#print axioms IU1796.Ground.trace_metric
#check IU1796.Ground.trace_embedding
#print axioms IU1796.Ground.trace_embedding
#check IU1796.Ground.dense_guest
#print axioms IU1796.Ground.dense_guest
#check IU1796.Ground.common
#print axioms IU1796.Ground.common
#check IU1796.Ground.shrink
#print axioms IU1796.Ground.shrink
#check IU1796.Ground.mult_iff
#print axioms IU1796.Ground.mult_iff
#check IU1796.Ground.advance_iff
#print axioms IU1796.Ground.advance_iff
#check IU1796.Ground.step_function
#print axioms IU1796.Ground.step_function
#check IU1796.Ground.left_basis
#print axioms IU1796.Ground.left_basis
#check IU1796.Ground.after_level
#print axioms IU1796.Ground.after_level
#check IU1796.Ground.later
#print axioms IU1796.Ground.later
#check IU1796.Ground.lengths
#print axioms IU1796.Ground.lengths
#check IU1796.Ground.contracts_cut
#print axioms IU1796.Ground.contracts_cut
#check IU1796.Ground.flip_bound
#print axioms IU1796.Ground.flip_bound
#check IU1796.Ground.reverse_sum
#print axioms IU1796.Ground.reverse_sum
#check IU1796.Ground.left_triangle
#print axioms IU1796.Ground.left_triangle
#check IU1796.Ground.one_index
#print axioms IU1796.Ground.one_index
#check IU1796.Ground.const_word
#print axioms IU1796.Ground.const_word
#check IU1796.Ground.one_edge
#print axioms IU1796.Ground.one_edge
#check IU1796.Ground.finite_bound
#print axioms IU1796.Ground.finite_bound
#check IU1796.Ground.open_if_local
#print axioms IU1796.Ground.open_if_local
#check IU1796.Ground.short_edges
#print axioms IU1796.Ground.short_edges
#check IU1796.Ground.balls_open
#print axioms IU1796.Ground.balls_open
#check IU1796.Ground.small_inside
#print axioms IU1796.Ground.small_inside
#check IU1796.Ground.metrize
#print axioms IU1796.Ground.metrize
#check IU1796.Ground.turn_mem
#print axioms IU1796.Ground.turn_mem
#check IU1796.Ground.conjugacy
#print axioms IU1796.Ground.conjugacy
#check IU1796.Ground.fractions
#print axioms IU1796.Ground.fractions
#check IU1796.Ground.Fractions.has
#print axioms IU1796.Ground.Fractions.has
#check IU1796.Ground.test_iff
#print axioms IU1796.Ground.test_iff
#check IU1796.Ground.all_balls
#print axioms IU1796.Ground.all_balls
#check IU1796.Ground.control_iff
#print axioms IU1796.Ground.control_iff
#check IU1796.Ground.all_moduli
#print axioms IU1796.Ground.all_moduli
#check IU1796.Ground.point_bound
#print axioms IU1796.Ground.point_bound
#check IU1796.Ground.ground_size
#print axioms IU1796.Ground.ground_size
#check IU1796.Ground.restricted_gauge
#print axioms IU1796.Ground.restricted_gauge
#check IU1796.Ground.embed_range
#print axioms IU1796.Ground.embed_range
#check IU1796.Ground.ordinal_copy
#print axioms IU1796.Ground.ordinal_copy
#check IU1796.Ground.copy_space
#print axioms IU1796.Ground.copy_space
#check IU1796.Ground.open_image
#print axioms IU1796.Ground.open_image
#check IU1796.Ground.copy_topology
#print axioms IU1796.Ground.copy_topology
#check IU1796.Ground.move_sections
#print axioms IU1796.Ground.move_sections
#check IU1796.Ground.copy_metric
#print axioms IU1796.Ground.copy_metric
#check IU1796.Ground.small_copy
#print axioms IU1796.Ground.small_copy
#check IU1796.Ground.dLaws
#print axioms IU1796.Ground.dLaws
#check IU1796.Ground.laws
#print axioms IU1796.Ground.laws
#check IU1796.Ground.group_of_laws
#print axioms IU1796.Ground.group_of_laws
#check IU1796.Ground.dOpens
#print axioms IU1796.Ground.dOpens
#check IU1796.Ground.opens_iff
#print axioms IU1796.Ground.opens_iff
#check IU1796.Ground.below_iff
#print axioms IU1796.Ground.below_iff
#check IU1796.Ground.addTest_iff
#print axioms IU1796.Ground.addTest_iff
#check IU1796.Ground.dBelow
#print axioms IU1796.Ground.dBelow
#check IU1796.Ground.dAddTest
#print axioms IU1796.Ground.dAddTest
#check IU1796.Ground.dDistance
#print axioms IU1796.Ground.dDistance
#check IU1796.Ground.dBallRules
#print axioms IU1796.Ground.dBallRules
#check IU1796.Ground.gauge_rules
#print axioms IU1796.Ground.gauge_rules
#check IU1796.Ground.rules_gauge
#print axioms IU1796.Ground.rules_gauge
#check IU1796.Ground.topology_unique
#print axioms IU1796.Ground.topology_unique
#check IU1796.Ground.dClean
#print axioms IU1796.Ground.dClean
#check IU1796.Ground.trim
#print axioms IU1796.Ground.trim
#check IU1796.Ground.dSizeTopology
#print axioms IU1796.Ground.dSizeTopology
#check IU1796.Ground.dGuest
#print axioms IU1796.Ground.dGuest
#check IU1796.Ground.guest_iff
#print axioms IU1796.Ground.guest_iff
#check IU1796.Ground.tuple_inj
#print axioms IU1796.Ground.tuple_inj
#check IU1796.Ground.prod_size
#print axioms IU1796.Ground.prod_size
#check IU1796.Ground.prod_hit
#print axioms IU1796.Ground.prod_hit
#check IU1796.Ground.diagram_box
#print axioms IU1796.Ground.diagram_box
#check IU1796.Ground.dEntry
#print axioms IU1796.Ground.dEntry
#check IU1796.Ground.entry_iff
#print axioms IU1796.Ground.entry_iff
#check IU1796.Ground.same_diagram
#print axioms IU1796.Ground.same_diagram
#check IU1796.Ground.member_unique
#print axioms IU1796.Ground.member_unique
#check IU1796.Ground.roster
#print axioms IU1796.Ground.roster
#check IU1796.Ground.dChartRule
#print axioms IU1796.Ground.dChartRule
#check IU1796.Ground.chart_iff
#print axioms IU1796.Ground.chart_iff
#check IU1796.Ground.chart_exists
#print axioms IU1796.Ground.chart_exists
#check IU1796.Ground.dSelectChart
#print axioms IU1796.Ground.dSelectChart
#check IU1796.Ground.chart_box
#print axioms IU1796.Ground.chart_box
#check IU1796.Ground.simultaneous
#print axioms IU1796.Ground.simultaneous
#check IU1796.Ground.dWordRules
#print axioms IU1796.Ground.dWordRules
#check IU1796.Ground.word_rules_iff
#print axioms IU1796.Ground.word_rules_iff
#check IU1796.Ground.letter_iff
#print axioms IU1796.Ground.letter_iff
#check IU1796.Ground.eval_exists
#print axioms IU1796.Ground.eval_exists
#check IU1796.Ground.post
#print axioms IU1796.Ground.post
#check IU1796.Ground.words_reflect
#print axioms IU1796.Ground.words_reflect
#check IU1796.Ground.reverse_copy
#print axioms IU1796.Ground.reverse_copy
#check IU1796.Ground.copy_words
#print axioms IU1796.Ground.copy_words
#check IU1796.Ground.dense_words
#print axioms IU1796.Ground.dense_words
#check IU1796.Ground.copy_abelian
#print axioms IU1796.Ground.copy_abelian
#check IU1796.Ground.commutes_iff
#print axioms IU1796.Ground.commutes_iff
#check IU1796.Ground.components_iff
#print axioms IU1796.Ground.components_iff
#check IU1796.Ground.abelian_roster
#print axioms IU1796.Ground.abelian_roster
#check IU1796.Ground.law_roster
#print axioms IU1796.Ground.law_roster
#check IU1796.Ground.index_balls
#print axioms IU1796.Ground.index_balls
#check IU1796.Ground.domain_rel
#print axioms IU1796.Ground.domain_rel
#check IU1796.Ground.tables
#print axioms IU1796.Ground.tables
#check IU1796.Ground.small_powers
#print axioms IU1796.Ground.small_powers
#check IU1796.Ground.dense_data
#print axioms IU1796.Ground.dense_data
#check IU1796.Ground.realize
#print axioms IU1796.Ground.realize
#check IU1796.Ground.positive_group_diagrams
#print axioms IU1796.Ground.positive_group_diagrams
#check IU1796.Ground.subfamily
#print axioms IU1796.Ground.subfamily
#check IU1796.Ground.factor
#print axioms IU1796.Ground.factor
#check IU1796.Ground.choose_rows
#print axioms IU1796.Ground.choose_rows
#check IU1796.Ground.point_iff
#print axioms IU1796.Ground.point_iff
#check IU1796.Ground.default_iff
#print axioms IU1796.Ground.default_iff
#check IU1796.Ground.sections
#print axioms IU1796.Ground.sections
#check IU1796.Ground.section_ext
#print axioms IU1796.Ground.section_ext
#check IU1796.Ground.empty_finite
#print axioms IU1796.Ground.empty_finite
#check IU1796.Ground.neutral_section
#print axioms IU1796.Ground.neutral_section
#check IU1796.Ground.plus_iff
#print axioms IU1796.Ground.plus_iff
#check IU1796.Ground.minus_iff
#print axioms IU1796.Ground.minus_iff
#check IU1796.Ground.sum_rows
#print axioms IU1796.Ground.sum_rows
#check IU1796.Ground.inv_rows
#print axioms IU1796.Ground.inv_rows
#check IU1796.Ground.restricted_group
#print axioms IU1796.Ground.restricted_group
#check IU1796.Ground.restricted_abelian
#print axioms IU1796.Ground.restricted_abelian
#check IU1796.Ground.spike_point
#print axioms IU1796.Ground.spike_point
#check IU1796.Ground.coordinate_axis
#print axioms IU1796.Ground.coordinate_axis
#check IU1796.Ground.sup_graph
#print axioms IU1796.Ground.sup_graph
#check IU1796.Ground.le_radius
#print axioms IU1796.Ground.le_radius
#check IU1796.Ground.radius_self
#print axioms IU1796.Ground.radius_self
#check IU1796.Ground.finite_tests
#print axioms IU1796.Ground.finite_tests
#check IU1796.Ground.small_fraction_set
#print axioms IU1796.Ground.small_fraction_set
#check IU1796.Ground.at_cut
#print axioms IU1796.Ground.at_cut
#check IU1796.Ground.supported
#print axioms IU1796.Ground.supported
#check IU1796.Ground.sup_round
#print axioms IU1796.Ground.sup_round
#check IU1796.Ground.at_control
#print axioms IU1796.Ground.at_control
#check IU1796.Ground.control_down
#print axioms IU1796.Ground.control_down
#check IU1796.Ground.sup_conjugacy
#print axioms IU1796.Ground.sup_conjugacy
#check IU1796.Ground.sup_core
#print axioms IU1796.Ground.sup_core
#check IU1796.Ground.axis_isometry
#print axioms IU1796.Ground.axis_isometry
#check IU1796.Ground.right_uniform
#print axioms IU1796.Ground.right_uniform
#check IU1796.Ground.two_steps
#print axioms IU1796.Ground.two_steps
#check IU1796.Ground.ball_topology
#print axioms IU1796.Ground.ball_topology
#check IU1796.Ground.center_open
#print axioms IU1796.Ground.center_open
#check IU1796.Ground.group_from_cuts
#print axioms IU1796.Ground.group_from_cuts
#check IU1796.Ground.gauge_of_core
#print axioms IU1796.Ground.gauge_of_core
#check IU1796.Ground.metrizable_gauge
#print axioms IU1796.Ground.metrizable_gauge
#check IU1796.Ground.gauge_embedding
#print axioms IU1796.Ground.gauge_embedding
#check IU1796.Ground.top_comp
#print axioms IU1796.Ground.top_comp
#check IU1796.Ground.product_model
#print axioms IU1796.Ground.product_model
#check IU1796.Ground.coord_post
#print axioms IU1796.Ground.coord_post
#check IU1796.Ground.restricted_words
#print axioms IU1796.Ground.restricted_words
#check IU1796.Ground.omega_le
#print axioms IU1796.Ground.omega_le
#check IU1796.Ground.count_power
#print axioms IU1796.Ground.count_power
#check IU1796.Ground.restricted_size
#print axioms IU1796.Ground.restricted_size
#check IU1796.Ground.weight_small
#print axioms IU1796.Ground.weight_small
#check IU1796.Ground.receive_product
#print axioms IU1796.Ground.receive_product
#check IU1796.Ground.positive_product_stage
#print axioms IU1796.Ground.positive_product_stage

open Lean in
run_cmd do
  let env ← getEnv
  let proofModules := #[`WeightCenters1796, `HullGroup1796, `TraceOpen1796, `DenseGuest1796, `CubeStep1796, `LeftBasis1796, `LeftContraction1796, `ReverseCost1796, `LeftBalls1796, `LeftGauge1796, `RationalRows1796, `WholeSize1796, `OrdinalCopy1796, `CopyTopology1796, `CopyGuest1796, `InternalLaw1796, `FractionLanguage1796, `GaugeSemantics1796, `GuestFormula1796, `DiagramBounds1796, `InternalRoster1796, `RosterCharts1796, `InternalWords1796, `LawsOnCopies1796, `ClassRosters1796, `IndexedTests1796, `PositiveProducer1796, `ProductSections1796, `ProductOperations1796, `RestrictedGroup1796, `CoordinateMaps1796, `FiniteTests1796, `UniformCuts1796, `ProductConjugacy1796, `ProductDistance1796, `OpenFromCuts1796, `ProductTopology1796, `ProductIdentities1796, `ProductSize1796, `PositiveProducts1796]
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut total : Nat := 0
  let modNames := env.header.moduleNames
  unless env.header.trustLevel == 0 do throwError "Expected trust level zero"
  logInfo m!"Trust level {env.header.trustLevel}"
  for (decl, ci) in env.constants do
    let some i := env.getModuleIdxFor? decl | continue
    let mod := modNames[i.toNat]!
    unless proofModules.contains mod do continue
    if ci.isUnsafe then throwError "Unsafe declaration {decl}"
    let ax ← collectAxioms decl
    for a in ax do
      unless standard.contains a do throwError "Unexpected axiom {a} in {decl}"
    logInfo m!"Checked {mod} {decl} {ax}"
    seen := seen.insert mod
    total := total + 1
  for m in proofModules do
    unless seen.contains m do throwError "Missing proof module {m}"
  logInfo m!"Axiom audit passed on {total} new declarations across {proofModules.size} modules"
  for m in modNames, info in env.header.moduleData do
    let deps := String.intercalate "," (info.imports.toList.map fun imp => toString imp.module)
    logInfo m!"Reachable {m} imports {deps}"
