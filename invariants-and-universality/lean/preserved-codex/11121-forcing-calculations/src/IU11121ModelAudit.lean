import IU11121Growth
import IU11121Weights
import IU11121PreserveFilter
import IU11121Ground
import IU11121Levels
import IU11121Transfer

/-! Semantic audit. Only the names in the theorem inventory have been proved. -/
set_option pp.fullNames true
set_option pp.proofs false
set_option pp.universes true
#print IU16410.Sets
#print IU16410.Formula.holds
#print IU16410.Sets.ZFC
#print IU16410.ZFCModel
#print IU16410.ConZFC
#print IU11121.FairProduct
#print IU11121.Positive
#print IU11121.Stronger
#print IU11121.GroundFilter
#print IU11121.Colored.OpenSimultaneous
#print IU11121.Colored.BlockHits
#print InvariantsUniversality.Transport.Transfer.fairBit
#print InvariantsUniversality.Transport.Transfer.fair
#print InvariantsAndUniversality.MeasureGeometry.EventMeasureAlgebra
#print IU11121.Forcing.Order
#print IU11121.Forcing.Refines
#print IU11121.Forcing.Entry
#print IU11121.Forcing.Forward
#print IU11121.Forcing.Triples
#print IU11121.Forcing.Certificate
#print IU11121.Forcing.Matches
#print IU11121.Forcing.InName
#print IU11121.Forcing.Forces
#print IU11121.Forcing.Misses
#print IU11121.Forcing.DecidesAt
#print IU11121.Forcing.Bad
#print IU11121.Forcing.Generic
#print IU11121.Forcing.Param
#print IU11121.Forcing.Query
#print IU11121.Forcing.pad
#print IU11121.Forcing.test
#print IU11121.Forcing.randomOrder
#print IU11121.Forcing.Seen
#print IU11121.Forcing.Equal
#print IU11121.Forcing.Member
#print IU11121.Forcing.Generic.rel
#print IU11121.Forcing.Generic.Domain
#print IU11121.Forcing.Generic.name
#print IU11121.Forcing.Generic.mem
#print IU11121.Forcing.Syntax.ex
#print IU11121.Forcing.Syntax.both
#print IU11121.Forcing.Syntax.either
#print IU11121.Forcing.Syntax.iffF
#print IU11121.Forcing.Syntax.pair
#print IU11121.Forcing.Syntax.ordered
#print IU11121.Forcing.Syntax.entry
#print IU11121.Forcing.Syntax.subset
#print IU11121.Forcing.Syntax.cap
#print IU11121.Forcing.Intersection
#print IU11121.Forcing.BitEvent
#print IU11121.Forcing.twice
#print IU11121.Forcing.unionEntry
#print IU11121.Measured.threshold
#print IU11121.Measured.phi
#print IU11121.Measured.Kind
#print IU11121.Measured.width
#print IU11121.Measured.Word
#print IU11121.Measured.Mask
#print IU11121.Measured.domain
#print IU11121.Measured.Extends
#print IU11121.Measured.Fits
#print IU11121.Measured.completions
#print IU11121.Measured.Creature
#print IU11121.Measured.Stronger
#print IU11121.Measured.Checks
#print IU11121.Measured.checks
#print IU11121.Measured.average
#print IU11121.Measured.F
#print IU11121.Measured.full
#print IU11121.Measured.Node
#print IU11121.Measured.Proper
#print IU11121.Measured.next
#print IU11121.Measured.Tree
#print IU11121.Measured.Front
#print IU11121.Measured.Growing
#print IU11121.Measured.cut
#print IU11121.Measured.Positive
#print IU11121.Measured.Q
#print IU11121.Measured.refines
#print IU11121.Measured.allTree
#print IU11121.Measured.fullCondition
#print IU11121.Measured.level
#print IU11121.Forcing.Club
#print IU11121.Forcing.Split
#print IU11121.Forcing.kind
#print IU11121.Forcing.IsPair
#print IU11121.Forcing.HasEdge
#print IU11121.Forcing.Stage
#print IU11121.Forcing.Prefix
#print IU11121.Forcing.Dom
#print IU11121.Forcing.Condition
#print IU11121.Forcing.Extension
#print IU11121.Forcing.segment
#print IU11121.InternalTree.numeral
#print IU11121.InternalTree.powerNat
#print IU11121.InternalTree.Growth
#print IU11121.InternalTree.Scale
#print IU11121.InternalTree.arity
#print IU11121.InternalTree.Node
#print IU11121.InternalTree.Mask
#print IU11121.InternalTree.Creature
#print IU11121.InternalTree.Cell
#print IU11121.InternalTree.Child
#print IU11121.InternalTree.Tree
#print IU11121.InternalTree.Norms
#print IU11121.InternalTree.Check
#print IU11121.InternalTree.LocalBound
#print IU11121.InternalTree.Positive
#print IU11121.InternalTree.Condition
#print IU11121.InternalTree.Refines
#print IU11121.InternalTree.order
#print IU11121.InternalTree.StageMeaning
#print IU11121.InternalTree.System
#print IU11121.Forcing.QuotientLaws
#print IU11121.Forcing.ProductConclusion
#print IU11121.Carlson.Code
#print IU11121.Carlson.value
#print IU11121.Carlson.Supports
#print IU11121.Carlson.law
#print IU11121.Carlson.meetCode
#print IU11121.Carlson.Readings
#print IU11121.Carlson.Readings.events
#print IU11121.Carlson.Readings.mass
#print IU11121.Carlson.Readings.extension
#print IU11121.Carlson.symbols
#print IU11121.Carlson.reindex
#print IU11121.Carlson.Pattern
#print IU11121.Carlson.Baire
#print IU11121.Carlson.Alphabet
#print IU11121.Carlson.add
#print IU11121.Carlson.ColumnData
#print IU11121.Carlson.Enlargements
#print IU11121.Carlson.Columns
#check IU11121.Forcing.Refines.trans
#check IU11121.Forcing.self
#check IU11121.Forcing.Entry.mono
#check IU11121.Forcing.Matches.mono
#check IU11121.Forcing.InName.mono
#check IU11121.Forcing.compose_forward
#check IU11121.Forcing.Matches.children
#check IU11121.Forcing.monotone
#check IU11121.Forcing.finite
#check IU11121.Forcing.generate
#check IU11121.Forcing.Generic.meets
#check IU11121.Forcing.random_filter
#check IU11121.Forcing.Generic.meet_below
#check IU11121.Forcing.Generic.equiv
#check IU11121.Forcing.Generic.change_member
#check IU11121.Forcing.Generic.name_eq
#check IU11121.Forcing.Generic.members
#check IU11121.Forcing.Generic.imp
#check IU11121.Forcing.Generic.all
#check IU11121.Forcing.Generic.truth
#check IU11121.Forcing.product_truth
#check IU11121.Forcing.first_field
#check IU11121.Forcing.second_field
#check IU11121.Forcing.map_unique
#check IU11121.Forcing.Syntax.holds_ex
#check IU11121.Forcing.Syntax.holds_both
#check IU11121.Forcing.Syntax.holds_either
#check IU11121.Forcing.Syntax.holds_iff
#check IU11121.Forcing.Syntax.holds_pair
#check IU11121.Forcing.Syntax.holds_ordered
#check IU11121.Forcing.Syntax.holds_entry
#check IU11121.Forcing.Syntax.holds_cap
#check IU11121.Forcing.intersection
#check IU11121.Forcing.cap_event
#check IU11121.Forcing.downward_code
#check IU11121.Forcing.restricted_sequence
#check IU11121.Forcing.agrees_sub
#check IU11121.Forcing.lift_event
#check IU11121.Forcing.filter_cap
#check IU11121.Forcing.filter_complement
#check IU11121.Forcing.filter_limit
#check IU11121.Forcing.singleton_iff
#check IU11121.Forcing.successor_iff
#check IU11121.Forcing.one_iff
#check IU11121.Forcing.two_iff
#check IU11121.Forcing.one_ne
#check IU11121.Forcing.singleton_map
#check IU11121.Forcing.finite_singleton
#check IU11121.Forcing.bit_event
#check IU11121.Forcing.bit_decision
#check IU11121.Forcing.array
#check IU11121.Forcing.empty_quotient
#check IU11121.Forcing.pairing_quotient
#check IU11121.Forcing.bound_first
#check IU11121.Forcing.bound_pair
#check IU11121.Forcing.union_name
#check IU11121.Forcing.union_quotient
#check IU11121.Measured.growth
#check IU11121.Measured.completions_mem
#check IU11121.Measured.inhabited_mask
#check IU11121.Measured.Stronger.refl
#check IU11121.Measured.Stronger.trans
#check IU11121.Measured.checking
#check IU11121.Measured.mono
#check IU11121.Measured.nonnegative
#check IU11121.Measured.at_most_one
#check IU11121.Measured.full_average
#check IU11121.Measured.Proper.next
#check IU11121.Measured.Proper.prefix
#check IU11121.Measured.refines.refl
#check IU11121.Measured.refines.trans
#check IU11121.Measured.allTree_norm
#check IU11121.Measured.allTree_cut
#check IU11121.Measured.toTop
#check IU11121.Measured.cut_bounds
#check IU11121.Measured.cut_decreasing
#check IU11121.Measured.level_front
#check IU11121.Measured.norms_iff
#check IU11121.Measured.empty_le_cut
#check IU11121.Measured.level_cut
#check IU11121.Measured.positive_iff
#check IU11121.Forcing.both_stages
#check IU11121.Forcing.unique_prefix
#check IU11121.Forcing.segment_semantics
#check IU11121.InternalTree.refl
#check IU11121.InternalTree.trans
#check IU11121.Forcing.product_consequences
#check IU11121.Forcing.ground_reduction
#check IU11121.Carlson.measurable_value
#check IU11121.Carlson.value_preimage
#check IU11121.Carlson.value_congr
#check IU11121.Carlson.coded
#check IU11121.Carlson.supports_value
#check IU11121.Carlson.baire_support
#check IU11121.Carlson.algebra_support
#check IU11121.Carlson.factor
#check IU11121.Carlson.fresh_joint
#check IU11121.Carlson.omitted_joint
#check IU11121.Carlson.never_hits
#check IU11121.Carlson.omit_null
#check IU11121.Carlson.fresh_block
#check IU11121.Carlson.meet_value
#check IU11121.Carlson.Readings.computes
#check IU11121.Carlson.Readings.zero
#check IU11121.Carlson.Readings.additive
#check IU11121.Carlson.Readings.extension_reads
#check IU11121.Carlson.Readings.on_generators
#check IU11121.Carlson.Readings.extends_product
#check IU11121.Carlson.symbols_small
#check IU11121.Carlson.local_congr
#check IU11121.Carlson.reindex_m
#check IU11121.Carlson.fair_reindex
#check IU11121.Carlson.reindex_measure
#check IU11121.Carlson.stable
#check IU11121.Carlson.contains
#check IU11121.Carlson.extend_bits
#check IU11121.Carlson.uniform_coordinate
#check IU11121.Carlson.project
#check IU11121.Carlson.extensions
#check IU11121.Carlson.third_ordinary
#check IU11121.Hull.countable_model
#check IU11121.Hull.extend
#check IU11121.stronger_self
#check IU11121.stronger_trans
#check IU11121.difference
#check IU11121.split_null
#check IU11121.Colored.open_synthesis
#check IU11121.Colored.leb_prob
#check InvariantsUniversality.Transport.ConditionalRead.exists_uniform_sample
#check InvariantsUniversality.Transport.ConditionalRead.exists_uniform_read
#check InvariantsUniversality.Transport.Transfer.fairStream_nullSingleton
#check MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj
#check ProbabilityTheory.iIndepFun_infinitePi
#print axioms IU11121.Forcing.Refines.trans
#print axioms IU11121.Forcing.self
#print axioms IU11121.Forcing.Entry.mono
#print axioms IU11121.Forcing.Matches.mono
#print axioms IU11121.Forcing.InName.mono
#print axioms IU11121.Forcing.compose_forward
#print axioms IU11121.Forcing.Matches.children
#print axioms IU11121.Forcing.monotone
#print axioms IU11121.Forcing.finite
#print axioms IU11121.Forcing.generate
#print axioms IU11121.Forcing.Generic.meets
#print axioms IU11121.Forcing.random_filter
#print axioms IU11121.Forcing.Generic.meet_below
#print axioms IU11121.Forcing.Generic.equiv
#print axioms IU11121.Forcing.Generic.change_member
#print axioms IU11121.Forcing.Generic.name_eq
#print axioms IU11121.Forcing.Generic.members
#print axioms IU11121.Forcing.Generic.imp
#print axioms IU11121.Forcing.Generic.all
#print axioms IU11121.Forcing.Generic.truth
#print axioms IU11121.Forcing.product_truth
#print axioms IU11121.Forcing.first_field
#print axioms IU11121.Forcing.second_field
#print axioms IU11121.Forcing.map_unique
#print axioms IU11121.Forcing.Syntax.holds_ex
#print axioms IU11121.Forcing.Syntax.holds_both
#print axioms IU11121.Forcing.Syntax.holds_either
#print axioms IU11121.Forcing.Syntax.holds_iff
#print axioms IU11121.Forcing.Syntax.holds_pair
#print axioms IU11121.Forcing.Syntax.holds_ordered
#print axioms IU11121.Forcing.Syntax.holds_entry
#print axioms IU11121.Forcing.Syntax.holds_cap
#print axioms IU11121.Forcing.intersection
#print axioms IU11121.Forcing.cap_event
#print axioms IU11121.Forcing.downward_code
#print axioms IU11121.Forcing.restricted_sequence
#print axioms IU11121.Forcing.agrees_sub
#print axioms IU11121.Forcing.lift_event
#print axioms IU11121.Forcing.filter_cap
#print axioms IU11121.Forcing.filter_complement
#print axioms IU11121.Forcing.filter_limit
#print axioms IU11121.Forcing.singleton_iff
#print axioms IU11121.Forcing.successor_iff
#print axioms IU11121.Forcing.one_iff
#print axioms IU11121.Forcing.two_iff
#print axioms IU11121.Forcing.one_ne
#print axioms IU11121.Forcing.singleton_map
#print axioms IU11121.Forcing.finite_singleton
#print axioms IU11121.Forcing.bit_event
#print axioms IU11121.Forcing.bit_decision
#print axioms IU11121.Forcing.array
#print axioms IU11121.Forcing.empty_quotient
#print axioms IU11121.Forcing.pairing_quotient
#print axioms IU11121.Forcing.bound_first
#print axioms IU11121.Forcing.bound_pair
#print axioms IU11121.Forcing.union_name
#print axioms IU11121.Forcing.union_quotient
#print axioms IU11121.Measured.growth
#print axioms IU11121.Measured.completions_mem
#print axioms IU11121.Measured.inhabited_mask
#print axioms IU11121.Measured.Stronger.refl
#print axioms IU11121.Measured.Stronger.trans
#print axioms IU11121.Measured.checking
#print axioms IU11121.Measured.mono
#print axioms IU11121.Measured.nonnegative
#print axioms IU11121.Measured.at_most_one
#print axioms IU11121.Measured.full_average
#print axioms IU11121.Measured.Proper.next
#print axioms IU11121.Measured.Proper.prefix
#print axioms IU11121.Measured.refines.refl
#print axioms IU11121.Measured.refines.trans
#print axioms IU11121.Measured.allTree_norm
#print axioms IU11121.Measured.allTree_cut
#print axioms IU11121.Measured.toTop
#print axioms IU11121.Measured.cut_bounds
#print axioms IU11121.Measured.cut_decreasing
#print axioms IU11121.Measured.level_front
#print axioms IU11121.Measured.norms_iff
#print axioms IU11121.Measured.empty_le_cut
#print axioms IU11121.Measured.level_cut
#print axioms IU11121.Measured.positive_iff
#print axioms IU11121.Forcing.both_stages
#print axioms IU11121.Forcing.unique_prefix
#print axioms IU11121.Forcing.segment_semantics
#print axioms IU11121.InternalTree.refl
#print axioms IU11121.InternalTree.trans
#print axioms IU11121.Forcing.product_consequences
#print axioms IU11121.Forcing.ground_reduction
#print axioms IU11121.Carlson.measurable_value
#print axioms IU11121.Carlson.value_preimage
#print axioms IU11121.Carlson.value_congr
#print axioms IU11121.Carlson.coded
#print axioms IU11121.Carlson.supports_value
#print axioms IU11121.Carlson.baire_support
#print axioms IU11121.Carlson.algebra_support
#print axioms IU11121.Carlson.factor
#print axioms IU11121.Carlson.fresh_joint
#print axioms IU11121.Carlson.omitted_joint
#print axioms IU11121.Carlson.never_hits
#print axioms IU11121.Carlson.omit_null
#print axioms IU11121.Carlson.fresh_block
#print axioms IU11121.Carlson.meet_value
#print axioms IU11121.Carlson.Readings.computes
#print axioms IU11121.Carlson.Readings.zero
#print axioms IU11121.Carlson.Readings.additive
#print axioms IU11121.Carlson.Readings.extension_reads
#print axioms IU11121.Carlson.Readings.on_generators
#print axioms IU11121.Carlson.Readings.extends_product
#print axioms IU11121.Carlson.symbols_small
#print axioms IU11121.Carlson.local_congr
#print axioms IU11121.Carlson.reindex_m
#print axioms IU11121.Carlson.fair_reindex
#print axioms IU11121.Carlson.reindex_measure
#print axioms IU11121.Carlson.stable
#print axioms IU11121.Carlson.contains
#print axioms IU11121.Carlson.extend_bits
#print axioms IU11121.Carlson.uniform_coordinate
#print axioms IU11121.Carlson.project
#print axioms IU11121.Carlson.extensions
#print axioms IU11121.Carlson.third_ordinary
#print axioms IU11121.Hull.countable_model
#print axioms IU11121.Hull.extend
#print axioms IU11121.stronger_self
#print axioms IU11121.stronger_trans
#print axioms IU11121.difference
#print axioms IU11121.split_null
#print axioms IU11121.Colored.open_synthesis
#print axioms IU11121.Colored.leb_prob
#print axioms InvariantsUniversality.Transport.ConditionalRead.exists_uniform_sample
#print axioms InvariantsUniversality.Transport.ConditionalRead.exists_uniform_read
#print axioms InvariantsUniversality.Transport.Transfer.fairStream_nullSingleton
#print axioms MeasureTheory.Measure.map_infinitePi_infinitePi_of_inj
#print axioms ProbabilityTheory.iIndepFun_infinitePi

#print IU16410.Sets.Cofinality
#print IU11121.RealizationSpectra
#print IU11121.ThreeModels
#print IU11121.First
#print IU11121.Second
#print IU11121.Third
#print IU11121.CommonSeed
#print IU11121.RandomOver
#print IU11121.Measured.multiplier
#print IU11121.Measured.exponent
#print IU11121.Measured.IntegerGrowth
#print IU11121.Measured.factor
#print IU11121.Measured.trunc
#print IU11121.Measured.Local
#print IU11121.Measured.IntegralPositive
#print IU11121.Carlson.fiber
#print IU11121.Carlson.included
#print IU11121.Carlson.generated
#print IU11121.Carlson.checkSet
#check IU11121.Measured.log_compare
#check IU11121.Measured.integer_growth_iff
#check IU11121.Measured.integer_scale
#check IU11121.Measured.scale_step
#check IU11121.Measured.trunc_step
#check IU11121.Measured.common_base
#check IU11121.Measured.local_exact
#check IU11121.Measured.subsolution
#check IU11121.Measured.integral_iff
#check IU11121.Carlson.small_sequences
#check IU11121.Carlson.bounded_read
#check IU11121.Carlson.good_column
#check IU11121.Carlson.carlson_filter
#check IU11121.Carlson.countable_bounds
#check IU11121.Carlson.below_generated
#check IU11121.Carlson.one_witness
#check IU11121.Carlson.generated_mono
#check IU11121.Carlson.meet_generated
#check IU11121.Carlson.proper_generated
#check IU11121.Carlson.includes_ground
#check IU11121.Carlson.random_filter_laws
#check InvariantsAndUniversality.MeasureGeometry.finiteMeasure_countable_essential_cover
#check exists_isStationary_preimage_singleton
#check isStationary_iUnion_iff
#print axioms IU11121.Measured.log_compare
#print axioms IU11121.Measured.integer_growth_iff
#print axioms IU11121.Measured.integer_scale
#print axioms IU11121.Measured.scale_step
#print axioms IU11121.Measured.trunc_step
#print axioms IU11121.Measured.common_base
#print axioms IU11121.Measured.local_exact
#print axioms IU11121.Measured.subsolution
#print axioms IU11121.Measured.integral_iff
#print axioms IU11121.Carlson.small_sequences
#print axioms IU11121.Carlson.bounded_read
#print axioms IU11121.Carlson.good_column
#print axioms IU11121.Carlson.carlson_filter
#print axioms IU11121.Carlson.countable_bounds
#print axioms IU11121.Carlson.below_generated
#print axioms IU11121.Carlson.one_witness
#print axioms IU11121.Carlson.generated_mono
#print axioms IU11121.Carlson.meet_generated
#print axioms IU11121.Carlson.proper_generated
#print axioms IU11121.Carlson.includes_ground
#print axioms IU11121.Carlson.random_filter_laws
#print axioms InvariantsAndUniversality.MeasureGeometry.finiteMeasure_countable_essential_cover
#print axioms exists_isStationary_preimage_singleton
#print axioms isStationary_iUnion_iff
