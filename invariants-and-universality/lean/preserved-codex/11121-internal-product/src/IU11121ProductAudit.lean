import IU11121InternalProduct
set_option pp.fullNames true
set_option pp.universes true
set_option format.width 120
#print IU16410.ZFCModel
#print IU16410.ConZFC
#print IU16410.Sets.Map
#print IU16410.Sets.Equinum
#print IU16410.Sets.AtMost
#print IU11121.Extension.Controls
#print IU11121.ProdSet
#print IU11121.NatAdd
#print IU11121.NatMul
#print IU11121.PosRat
#print IU11121.Ratio
#print IU11121.RatLT
#print IU11121.RatSum
#print IU11121.Cut
#print IU11121.UnitOne
#print IU11121.Add
#print IU11121.UnionSeq
#print IU11121.Inc
#print IU11121.FiniteSubset
#print IU11121.Cylinder
#print IU11121.Sigma
#print IU11121.Generated
#print IU11121.Probability
#print IU11121.FairProduct
#print IU11121.Pre
#print IU11121.Meas
#print IU11121.RandomOver
#check IU11121.Extension.native_reduction
#check IU11121.Extension.native_product

-- IU11121Generated
#print IU11121.ProductSpace.Space
#print axioms IU11121.ProductSpace.Space
#print IU11121.ProductSpace.Basic
#print axioms IU11121.ProductSpace.Basic
#print IU11121.ProductSpace.Algebra
#print axioms IU11121.ProductSpace.Algebra
#print IU11121.ProductSpace.Raw
#print axioms IU11121.ProductSpace.Raw
#check IU11121.ProductSpace.dRaw
#print axioms IU11121.ProductSpace.dRaw
#check IU11121.ProductSpace.raw_iff
#print axioms IU11121.ProductSpace.raw_iff
#print IU11121.ProductSpace.CodedUnion
#print axioms IU11121.ProductSpace.CodedUnion
#check IU11121.ProductSpace.union_iff
#print axioms IU11121.ProductSpace.union_iff
#print IU11121.ProductSpace.Closed
#print axioms IU11121.ProductSpace.Closed
#check IU11121.ProductSpace.dClosed
#print axioms IU11121.ProductSpace.dClosed
#check IU11121.ProductSpace.closed_iff
#print axioms IU11121.ProductSpace.closed_iff
#check IU11121.ProductSpace.raw_sub
#print axioms IU11121.ProductSpace.raw_sub
#check IU11121.ProductSpace.gen
#print axioms IU11121.ProductSpace.gen
#check IU11121.ProductSpace.build
#print axioms IU11121.ProductSpace.build
#check IU11121.ProductSpace.build_at
#print axioms IU11121.ProductSpace.build_at

-- IU11121PatternsGround
#check IU11121.ProductSpace.smaller_domain
#print axioms IU11121.ProductSpace.smaller_domain
#check IU11121.ProductSpace.restrict_map
#print axioms IU11121.ProductSpace.restrict_map
#print IU11121.ProductSpace.Pads
#print axioms IU11121.ProductSpace.Pads
#check IU11121.ProductSpace.pad
#print axioms IU11121.ProductSpace.pad
#check IU11121.ProductSpace.cylinder
#print axioms IU11121.ProductSpace.cylinder
#check IU11121.ProductSpace.cylinder_unique
#print axioms IU11121.ProductSpace.cylinder_unique
#check IU11121.ProductSpace.cylinder_compatible
#print axioms IU11121.ProductSpace.cylinder_compatible
#check IU11121.ProductSpace.partition
#print axioms IU11121.ProductSpace.partition
#check IU11121.ProductSpace.event_empty
#print axioms IU11121.ProductSpace.event_empty

-- IU11121Preimages
#print IU11121.ProductSpace.Pull
#print axioms IU11121.ProductSpace.Pull
#check IU11121.ProductSpace.dPull
#print axioms IU11121.ProductSpace.dPull
#check IU11121.ProductSpace.pull_iff
#print axioms IU11121.ProductSpace.pull_iff
#check IU11121.ProductSpace.gather
#print axioms IU11121.ProductSpace.gather
#check IU11121.ProductSpace.union_event
#print axioms IU11121.ProductSpace.union_event
#check IU11121.ProductSpace.basic_meas
#print axioms IU11121.ProductSpace.basic_meas

-- IU11121Retraction
#print IU11121.ProductSpace.Restricts
#print axioms IU11121.ProductSpace.Restricts
#print IU11121.ProductSpace.Fills
#print axioms IU11121.ProductSpace.Fills
#check IU11121.ProductSpace.restriction
#print axioms IU11121.ProductSpace.restriction
#check IU11121.ProductSpace.filler
#print axioms IU11121.ProductSpace.filler
#check IU11121.ProductSpace.filler_meas
#print axioms IU11121.ProductSpace.filler_meas
#check IU11121.ProductSpace.right_inverse
#print axioms IU11121.ProductSpace.right_inverse

-- IU11121FactorGround
#check IU11121.ProductSpace.recover
#print axioms IU11121.ProductSpace.recover
#print IU11121.ProductSpace.Factor
#print axioms IU11121.ProductSpace.Factor
#check IU11121.ProductSpace.factor_iff
#print axioms IU11121.ProductSpace.factor_iff
#check IU11121.ProductSpace.factor_algebra
#print axioms IU11121.ProductSpace.factor_algebra
#check IU11121.ProductSpace.factor_event
#print axioms IU11121.ProductSpace.factor_event
#check IU11121.ProductSpace.common
#print axioms IU11121.ProductSpace.common
#check IU11121.ProductSpace.sequence_readout
#print axioms IU11121.ProductSpace.sequence_readout

-- IU11121Maximal
#print IU11121.ProductSpace.Line
#print axioms IU11121.ProductSpace.Line
#print IU11121.ProductSpace.Sup
#print axioms IU11121.ProductSpace.Sup
#print IU11121.ProductSpace.Tower
#print axioms IU11121.ProductSpace.Tower
#check IU11121.ProductSpace.sup_rule
#print axioms IU11121.ProductSpace.sup_rule
#check IU11121.ProductSpace.sup_le
#print axioms IU11121.ProductSpace.sup_le
#check IU11121.ProductSpace.le_sup
#print axioms IU11121.ProductSpace.le_sup
#check IU11121.ProductSpace.join_sub
#print axioms IU11121.ProductSpace.join_sub
#check IU11121.ProductSpace.connected
#print axioms IU11121.ProductSpace.connected

-- IU11121MaximalChain
#check IU11121.ProductSpace.sub_eq
#print axioms IU11121.ProductSpace.sub_eq
#check IU11121.ProductSpace.least_line
#print axioms IU11121.ProductSpace.least_line
#check IU11121.ProductSpace.maximal
#print axioms IU11121.ProductSpace.maximal

-- IU11121Ultra
#print IU11121.ProductSpace.Proper
#print axioms IU11121.ProductSpace.Proper
#print IU11121.ProductSpace.Ultra
#print axioms IU11121.ProductSpace.Ultra
#check IU11121.ProductSpace.dProper
#print axioms IU11121.ProductSpace.dProper
#check IU11121.ProductSpace.inherited
#print axioms IU11121.ProductSpace.inherited
#check IU11121.ProductSpace.ultra
#print axioms IU11121.ProductSpace.ultra
#check IU11121.ProductSpace.ultra_split
#print axioms IU11121.ProductSpace.ultra_split

-- IU11121FiniteInduction
#check IU11121.ProductSpace.empty_bound
#print axioms IU11121.ProductSpace.empty_bound
#check IU11121.ProductSpace.finite_zero
#print axioms IU11121.ProductSpace.finite_zero
#check IU11121.ProductSpace.remove_last
#print axioms IU11121.ProductSpace.remove_last
#check IU11121.ProductSpace.finite_induction
#print axioms IU11121.ProductSpace.finite_induction
#check IU11121.ProductSpace.finite_join
#print axioms IU11121.ProductSpace.finite_join

-- IU11121Cluster
#print IU11121.ProductSpace.Local
#print axioms IU11121.ProductSpace.Local
#check IU11121.ProductSpace.bit_set
#print axioms IU11121.ProductSpace.bit_set
#check IU11121.ProductSpace.point
#print axioms IU11121.ProductSpace.point
#check IU11121.ProductSpace.finite_test
#print axioms IU11121.ProductSpace.finite_test
#check IU11121.ProductSpace.cluster
#print axioms IU11121.ProductSpace.cluster

-- IU11121Compact
#print IU11121.ProductSpace.PrefixHit
#print axioms IU11121.ProductSpace.PrefixHit
#print IU11121.ProductSpace.Tails
#print axioms IU11121.ProductSpace.Tails
#check IU11121.ProductSpace.prefix_sub
#print axioms IU11121.ProductSpace.prefix_sub
#check IU11121.ProductSpace.compact
#print axioms IU11121.ProductSpace.compact
#check IU11121.ProductSpace.inc_all
#print axioms IU11121.ProductSpace.inc_all
#check IU11121.ProductSpace.stabilizes
#print axioms IU11121.ProductSpace.stabilizes

-- IU11121Counting
#check IU11121.ProductSpace.no_shrink
#print axioms IU11121.ProductSpace.no_shrink
#check IU11121.ProductSpace.num_card
#print axioms IU11121.ProductSpace.num_card
#check IU11121.ProductSpace.finite_of_bound
#print axioms IU11121.ProductSpace.finite_of_bound
#check IU11121.ProductSpace.finite_num
#print axioms IU11121.ProductSpace.finite_num
#print IU11121.ProductSpace.size
#print axioms IU11121.ProductSpace.size
#check IU11121.ProductSpace.size_spec
#print axioms IU11121.ProductSpace.size_spec
#check IU11121.ProductSpace.count_le
#print axioms IU11121.ProductSpace.count_le
#check IU11121.ProductSpace.count_eq
#print axioms IU11121.ProductSpace.count_eq
#check IU11121.ProductSpace.count_eq_num
#print axioms IU11121.ProductSpace.count_eq_num

-- IU11121FiniteProduct
#check IU11121.ProductSpace.fin_sub
#print axioms IU11121.ProductSpace.fin_sub
#check IU11121.ProductSpace.fin_cover
#print axioms IU11121.ProductSpace.fin_cover
#check IU11121.ProductSpace.finite_prod
#print axioms IU11121.ProductSpace.finite_prod
#check IU11121.ProductSpace.finite_space
#print axioms IU11121.ProductSpace.finite_space

-- IU11121Tables
#print IU11121.ProductSpace.Table
#print axioms IU11121.ProductSpace.Table
#print IU11121.ProductSpace.Reads
#print axioms IU11121.ProductSpace.Reads
#check IU11121.ProductSpace.graph_sub
#print axioms IU11121.ProductSpace.graph_sub
#check IU11121.ProductSpace.tabulate
#print axioms IU11121.ProductSpace.tabulate
#check IU11121.ProductSpace.evaluates
#print axioms IU11121.ProductSpace.evaluates
#check IU11121.ProductSpace.table_reads
#print axioms IU11121.ProductSpace.table_reads
#check IU11121.ProductSpace.table_small
#print axioms IU11121.ProductSpace.table_small
#check IU11121.ProductSpace.raw_controls
#print axioms IU11121.ProductSpace.raw_controls
#check IU11121.ProductSpace.single_table
#print axioms IU11121.ProductSpace.single_table
#check IU11121.ProductSpace.event_cup
#print axioms IU11121.ProductSpace.event_cup
#check IU11121.ProductSpace.table_event
#print axioms IU11121.ProductSpace.table_event
#check IU11121.ProductSpace.local_event
#print axioms IU11121.ProductSpace.local_event

-- IU11121Refine
#check IU11121.ProductSpace.mono_controls
#print axioms IU11121.ProductSpace.mono_controls
#check IU11121.ProductSpace.merge
#print axioms IU11121.ProductSpace.merge
#check IU11121.ProductSpace.restricted
#print axioms IU11121.ProductSpace.restricted
#check IU11121.ProductSpace.sub_unique
#print axioms IU11121.ProductSpace.sub_unique
#check IU11121.ProductSpace.refine_equiv
#print axioms IU11121.ProductSpace.refine_equiv
#check IU11121.ProductSpace.full_table
#print axioms IU11121.ProductSpace.full_table

-- IU11121CardinalOps
#print IU11121.ProductSpace.N
#print axioms IU11121.ProductSpace.N
#print IU11121.ProductSpace.N.val
#print axioms IU11121.ProductSpace.N.val
#check IU11121.ProductSpace.N.num
#print axioms IU11121.ProductSpace.N.num
#check IU11121.ProductSpace.N.finite
#print axioms IU11121.ProductSpace.N.finite
#check IU11121.ProductSpace.N.ext
#print axioms IU11121.ProductSpace.N.ext
#check IU11121.ProductSpace.N.instZero
#print axioms IU11121.ProductSpace.N.instZero
#check IU11121.ProductSpace.N.instOne
#print axioms IU11121.ProductSpace.N.instOne
#check IU11121.ProductSpace.N.instLinearOrder
#print axioms IU11121.ProductSpace.N.instLinearOrder
#check IU11121.ProductSpace.N.sub
#print axioms IU11121.ProductSpace.N.sub
#check IU11121.ProductSpace.N.lt
#print axioms IU11121.ProductSpace.N.lt
#check IU11121.ProductSpace.N.nonneg
#print axioms IU11121.ProductSpace.N.nonneg
#check IU11121.ProductSpace.N.pos
#print axioms IU11121.ProductSpace.N.pos
#check IU11121.ProductSpace.N.one_pos
#print axioms IU11121.ProductSpace.N.one_pos
#print IU11121.ProductSpace.number
#print axioms IU11121.ProductSpace.number
#check IU11121.ProductSpace.number_eq
#print axioms IU11121.ProductSpace.number_eq
#check IU11121.ProductSpace.number_le
#print axioms IU11121.ProductSpace.number_le
#check IU11121.ProductSpace.number_val
#print axioms IU11121.ProductSpace.number_val
#check IU11121.ProductSpace.number_zero
#print axioms IU11121.ProductSpace.number_zero
#check IU11121.ProductSpace.inhabited_of_ne
#print axioms IU11121.ProductSpace.inhabited_of_ne
#check IU11121.ProductSpace.number_pos
#print axioms IU11121.ProductSpace.number_pos
#check IU11121.ProductSpace.strict_subset
#print axioms IU11121.ProductSpace.strict_subset

-- IU11121Times
#check IU11121.ProductSpace.instMulN_iU11121Times
#print axioms IU11121.ProductSpace.instMulN_iU11121Times
#check IU11121.ProductSpace.prod_count
#print axioms IU11121.ProductSpace.prod_count
#check IU11121.ProductSpace.count_prod
#print axioms IU11121.ProductSpace.count_prod
#check IU11121.ProductSpace.mul_iff
#print axioms IU11121.ProductSpace.mul_iff
#check IU11121.ProductSpace.times_comm
#print axioms IU11121.ProductSpace.times_comm
#check IU11121.ProductSpace.times_assoc
#print axioms IU11121.ProductSpace.times_assoc
#check IU11121.ProductSpace.times_zero
#print axioms IU11121.ProductSpace.times_zero
#check IU11121.ProductSpace.times_one
#print axioms IU11121.ProductSpace.times_one
#check IU11121.ProductSpace.times_lt
#print axioms IU11121.ProductSpace.times_lt
#check IU11121.ProductSpace.times_iff
#print axioms IU11121.ProductSpace.times_iff
#check IU11121.ProductSpace.times_pos
#print axioms IU11121.ProductSpace.times_pos

-- IU11121DisjointSum
#check IU11121.ProductSpace.union_set
#print axioms IU11121.ProductSpace.union_set
#check IU11121.ProductSpace.finite_union
#print axioms IU11121.ProductSpace.finite_union
#check IU11121.ProductSpace.sum_bound
#print axioms IU11121.ProductSpace.sum_bound
#check IU11121.ProductSpace.bij_image
#print axioms IU11121.ProductSpace.bij_image
#check IU11121.ProductSpace.split_sum
#print axioms IU11121.ProductSpace.split_sum
#check IU11121.ProductSpace.singleton_count
#print axioms IU11121.ProductSpace.singleton_count
#check IU11121.ProductSpace.fin_single
#print axioms IU11121.ProductSpace.fin_single
#check IU11121.ProductSpace.plus_exists
#print axioms IU11121.ProductSpace.plus_exists

-- IU11121Plus
#check IU11121.ProductSpace.instAddN_iU11121Plus
#print axioms IU11121.ProductSpace.instAddN_iU11121Plus
#check IU11121.ProductSpace.plus_spec
#print axioms IU11121.ProductSpace.plus_spec
#check IU11121.ProductSpace.plus_le
#print axioms IU11121.ProductSpace.plus_le
#check IU11121.ProductSpace.add_iff
#print axioms IU11121.ProductSpace.add_iff
#check IU11121.ProductSpace.sum_count
#print axioms IU11121.ProductSpace.sum_count
#check IU11121.ProductSpace.pieces
#print axioms IU11121.ProductSpace.pieces
#check IU11121.ProductSpace.plus_comm
#print axioms IU11121.ProductSpace.plus_comm
#check IU11121.ProductSpace.plus_zero
#print axioms IU11121.ProductSpace.plus_zero
#check IU11121.ProductSpace.plus_assoc
#print axioms IU11121.ProductSpace.plus_assoc
#check IU11121.ProductSpace.left_dist
#print axioms IU11121.ProductSpace.left_dist

-- IU11121Ordered
#check IU11121.ProductSpace.instCommSemiringN_iU11121Ordered
#print axioms IU11121.ProductSpace.instCommSemiringN_iU11121Ordered
#check IU11121.ProductSpace.plus_incr
#print axioms IU11121.ProductSpace.plus_incr
#check IU11121.ProductSpace.gap
#print axioms IU11121.ProductSpace.gap
#check IU11121.ProductSpace.plus_strict
#print axioms IU11121.ProductSpace.plus_strict
#check IU11121.ProductSpace.instIsStrictOrderedRingN_iU11121Ordered
#print axioms IU11121.ProductSpace.instIsStrictOrderedRingN_iU11121Ordered

-- IU11121Fractions
#print IU11121.ProductSpace.frac
#print axioms IU11121.ProductSpace.frac
#check IU11121.ProductSpace.ratio
#print axioms IU11121.ProductSpace.ratio
#check IU11121.ProductSpace.positive
#print axioms IU11121.ProductSpace.positive
#check IU11121.ProductSpace.read_pos
#print axioms IU11121.ProductSpace.read_pos
#check IU11121.ProductSpace.decompose
#print axioms IU11121.ProductSpace.decompose
#check IU11121.ProductSpace.frac_lt
#print axioms IU11121.ProductSpace.frac_lt
#check IU11121.ProductSpace.frac_sum
#print axioms IU11121.ProductSpace.frac_sum
#check IU11121.ProductSpace.cross_trans
#print axioms IU11121.ProductSpace.cross_trans
#check IU11121.ProductSpace.between_frac
#print axioms IU11121.ProductSpace.between_frac

-- IU11121Lower
#print IU11121.ProductSpace.Low
#print axioms IU11121.ProductSpace.Low
#check IU11121.ProductSpace.dLow
#print axioms IU11121.ProductSpace.dLow
#print IU11121.ProductSpace.Weight
#print axioms IU11121.ProductSpace.Weight
#check IU11121.ProductSpace.low_sub
#print axioms IU11121.ProductSpace.low_sub
#check IU11121.ProductSpace.low_set
#print axioms IU11121.ProductSpace.low_set
#check IU11121.ProductSpace.weight_unique
#print axioms IU11121.ProductSpace.weight_unique
#check IU11121.ProductSpace.weight_zero
#print axioms IU11121.ProductSpace.weight_zero
#check IU11121.ProductSpace.weight_pos
#print axioms IU11121.ProductSpace.weight_pos
#check IU11121.ProductSpace.weight_unit
#print axioms IU11121.ProductSpace.weight_unit
#check IU11121.ProductSpace.weight_cut
#print axioms IU11121.ProductSpace.weight_cut

-- IU11121CutSum
#check IU11121.ProductSpace.split_frac
#print axioms IU11121.ProductSpace.split_frac
#check IU11121.ProductSpace.below_or_zero
#print axioms IU11121.ProductSpace.below_or_zero
#check IU11121.ProductSpace.weight_add
#print axioms IU11121.ProductSpace.weight_add

-- IU11121Scale
#check IU11121.ProductSpace.weight_scale
#print axioms IU11121.ProductSpace.weight_scale
#check IU11121.ProductSpace.weight_mono
#print axioms IU11121.ProductSpace.weight_mono
#check IU11121.ProductSpace.space_pos
#print axioms IU11121.ProductSpace.space_pos
#check IU11121.ProductSpace.refine_count
#print axioms IU11121.ProductSpace.refine_count
#check IU11121.ProductSpace.controls_space
#print axioms IU11121.ProductSpace.controls_space
#check IU11121.ProductSpace.refine_weight
#print axioms IU11121.ProductSpace.refine_weight
#print IU11121.ProductSpace.Score
#print axioms IU11121.ProductSpace.Score
#check IU11121.ProductSpace.read_score
#print axioms IU11121.ProductSpace.read_score

-- IU11121GroundScore
#print IU11121.ProductSpace.CodedScore
#print axioms IU11121.ProductSpace.CodedScore
#check IU11121.ProductSpace.dCodedScore
#print axioms IU11121.ProductSpace.dCodedScore
#check IU11121.ProductSpace.score_iff
#print axioms IU11121.ProductSpace.score_iff
#check IU11121.ProductSpace.dLocal
#print axioms IU11121.ProductSpace.dLocal
#print IU11121.ProductSpace.FieldOf
#print axioms IU11121.ProductSpace.FieldOf
#print IU11121.ProductSpace.Ledger
#print axioms IU11121.ProductSpace.Ledger
#check IU11121.ProductSpace.ledger
#print axioms IU11121.ProductSpace.ledger
#check IU11121.ProductSpace.value
#print axioms IU11121.ProductSpace.value

-- IU11121LocalField
#check IU11121.ProductSpace.simultaneous
#print axioms IU11121.ProductSpace.simultaneous
#check IU11121.ProductSpace.local_diff
#print axioms IU11121.ProductSpace.local_diff
#check IU11121.ProductSpace.union_control
#print axioms IU11121.ProductSpace.union_control
#check IU11121.ProductSpace.union_sub
#print axioms IU11121.ProductSpace.union_sub
#check IU11121.ProductSpace.local_cup
#print axioms IU11121.ProductSpace.local_cup
#check IU11121.ProductSpace.local_full
#print axioms IU11121.ProductSpace.local_full
#check IU11121.ProductSpace.local_empty
#print axioms IU11121.ProductSpace.local_empty
#check IU11121.ProductSpace.field_gen
#print axioms IU11121.ProductSpace.field_gen
#check IU11121.ProductSpace.table_union
#print axioms IU11121.ProductSpace.table_union
#check IU11121.ProductSpace.table_disjoint
#print axioms IU11121.ProductSpace.table_disjoint
#check IU11121.ProductSpace.table_mono
#print axioms IU11121.ProductSpace.table_mono

-- IU11121Premeasure
#check IU11121.ProductSpace.score_cut
#print axioms IU11121.ProductSpace.score_cut
#check IU11121.ProductSpace.norm
#print axioms IU11121.ProductSpace.norm
#check IU11121.ProductSpace.score_mono
#print axioms IU11121.ProductSpace.score_mono
#check IU11121.ProductSpace.score_add
#print axioms IU11121.ProductSpace.score_add
#check IU11121.ProductSpace.score_continuous
#print axioms IU11121.ProductSpace.score_continuous
#check IU11121.ProductSpace.cylinder_value
#print axioms IU11121.ProductSpace.cylinder_value
#check IU11121.ProductSpace.uniform
#print axioms IU11121.ProductSpace.uniform

-- IU11121FieldProduct
#print IU11121.ProductSpace.Premeasure
#print axioms IU11121.ProductSpace.Premeasure
#check IU11121.ProductSpace.premeasure
#print axioms IU11121.ProductSpace.premeasure
#check IU11121.ProductSpace.field_product
#print axioms IU11121.ProductSpace.field_product
#check IU11121.ProductSpace.finite_coordinates
#print axioms IU11121.ProductSpace.finite_coordinates
#check IU11121.ProductSpace.finite_probability
#print axioms IU11121.ProductSpace.finite_probability
#check IU11121.ProductSpace.empty_product
#print axioms IU11121.ProductSpace.empty_product
#check IU11121.ProductSpace.empty_random
#print axioms IU11121.ProductSpace.empty_random

-- IU11121Covers
#print IU11121.ProductSpace.Covers
#print axioms IU11121.ProductSpace.Covers
#print IU11121.ProductSpace.Exceeds
#print axioms IU11121.ProductSpace.Exceeds
#print IU11121.ProductSpace.Above
#print axioms IU11121.ProductSpace.Above
#print IU11121.ProductSpace.OuterLow
#print axioms IU11121.ProductSpace.OuterLow
#print IU11121.ProductSpace.Outer
#print axioms IU11121.ProductSpace.Outer
#print IU11121.ProductSpace.Chain
#print axioms IU11121.ProductSpace.Chain
#print IU11121.ProductSpace.Hits
#print axioms IU11121.ProductSpace.Hits
#print IU11121.ProductSpace.Greater
#print axioms IU11121.ProductSpace.Greater
#print IU11121.ProductSpace.Strong
#print axioms IU11121.ProductSpace.Strong
#check IU11121.ProductSpace.chain_iff
#print axioms IU11121.ProductSpace.chain_iff
#check IU11121.ProductSpace.hits_iff
#print axioms IU11121.ProductSpace.hits_iff
#check IU11121.ProductSpace.greater_iff
#print axioms IU11121.ProductSpace.greater_iff
#check IU11121.ProductSpace.strong_iff
#print axioms IU11121.ProductSpace.strong_iff
#check IU11121.ProductSpace.dStrong
#print axioms IU11121.ProductSpace.dStrong
#check IU11121.ProductSpace.dRat
#print axioms IU11121.ProductSpace.dRat
#check IU11121.ProductSpace.dLt
#print axioms IU11121.ProductSpace.dLt
#print IU11121.ProductSpace.RawOuter
#print axioms IU11121.ProductSpace.RawOuter
#check IU11121.ProductSpace.dRawOuter
#print axioms IU11121.ProductSpace.dRawOuter
#check IU11121.ProductSpace.raw_outer_iff
#print axioms IU11121.ProductSpace.raw_outer_iff

-- IU11121OuterMap
#print IU11121.ProductSpace.ExtensionMap
#print axioms IU11121.ProductSpace.ExtensionMap
#check IU11121.ProductSpace.outer_map
#print axioms IU11121.ProductSpace.outer_map
#check IU11121.ProductSpace.outer_mono
#print axioms IU11121.ProductSpace.outer_mono
#check IU11121.ProductSpace.rate_trans
#print axioms IU11121.ProductSpace.rate_trans
#check IU11121.ProductSpace.rate_between
#print axioms IU11121.ProductSpace.rate_between
#check IU11121.ProductSpace.under
#print axioms IU11121.ProductSpace.under
#check IU11121.ProductSpace.constant_cover
#print axioms IU11121.ProductSpace.constant_cover
#check IU11121.ProductSpace.outer_bound
#print axioms IU11121.ProductSpace.outer_bound
#check IU11121.ProductSpace.outer_cut
#print axioms IU11121.ProductSpace.outer_cut
#check IU11121.ProductSpace.outer_extends
#print axioms IU11121.ProductSpace.outer_extends

-- IU11121Diagonal
#print IU11121.ProductSpace.Prefix
#print axioms IU11121.ProductSpace.Prefix
#print IU11121.ProductSpace.ArrayOf
#print axioms IU11121.ProductSpace.ArrayOf
#check IU11121.ProductSpace.prefix_iff
#print axioms IU11121.ProductSpace.prefix_iff
#check IU11121.ProductSpace.prefix_exists
#print axioms IU11121.ProductSpace.prefix_exists
#check IU11121.ProductSpace.diagonal
#print axioms IU11121.ProductSpace.diagonal
#check IU11121.ProductSpace.lift_inc
#print axioms IU11121.ProductSpace.lift_inc
#check IU11121.ProductSpace.bound_two
#print axioms IU11121.ProductSpace.bound_two

-- IU11121IncreasingOpen
#print IU11121.ProductSpace.Opens
#print axioms IU11121.ProductSpace.Opens
#check IU11121.ProductSpace.opens_basic
#print axioms IU11121.ProductSpace.opens_basic
#check IU11121.ProductSpace.opens_event
#print axioms IU11121.ProductSpace.opens_event
#check IU11121.ProductSpace.gather_opens
#print axioms IU11121.ProductSpace.gather_opens
#check IU11121.ProductSpace.opens_unions
#print axioms IU11121.ProductSpace.opens_unions
#check IU11121.ProductSpace.open_cost
#print axioms IU11121.ProductSpace.open_cost
#check IU11121.ProductSpace.opens_continuity
#print axioms IU11121.ProductSpace.opens_continuity

-- IU11121Cofinal
#print IU11121.ProductSpace.Limit
#print axioms IU11121.ProductSpace.Limit
#check IU11121.ProductSpace.limit_sub
#print axioms IU11121.ProductSpace.limit_sub
#check IU11121.ProductSpace.limit_null
#print axioms IU11121.ProductSpace.limit_null
#check IU11121.ProductSpace.limit_ext
#print axioms IU11121.ProductSpace.limit_ext
#check IU11121.ProductSpace.limit_pos
#print axioms IU11121.ProductSpace.limit_pos
#check IU11121.ProductSpace.limit_choice
#print axioms IU11121.ProductSpace.limit_choice
#check IU11121.ProductSpace.limit_add
#print axioms IU11121.ProductSpace.limit_add
#check IU11121.ProductSpace.field_limit
#print axioms IU11121.ProductSpace.field_limit

-- IU11121OpenAdd
#check IU11121.ProductSpace.union_maps
#print axioms IU11121.ProductSpace.union_maps
#check IU11121.ProductSpace.union_maps_un
#print axioms IU11121.ProductSpace.union_maps_un
#check IU11121.ProductSpace.opens_add
#print axioms IU11121.ProductSpace.opens_add
#check IU11121.ProductSpace.opens_union
#print axioms IU11121.ProductSpace.opens_union

-- IU11121Envelopes
#check IU11121.ProductSpace.upper_approx
#print axioms IU11121.ProductSpace.upper_approx
#print IU11121.ProductSpace.SimpleOpen
#print axioms IU11121.ProductSpace.SimpleOpen
#check IU11121.ProductSpace.simple_open
#print axioms IU11121.ProductSpace.simple_open
#check IU11121.ProductSpace.dOpen
#print axioms IU11121.ProductSpace.dOpen
#check IU11121.ProductSpace.family_opens
#print axioms IU11121.ProductSpace.family_opens
#check IU11121.ProductSpace.simultaneous_approx
#print axioms IU11121.ProductSpace.simultaneous_approx

-- IU11121Separate
#check IU11121.ProductSpace.subtract_seq
#print axioms IU11121.ProductSpace.subtract_seq
#check IU11121.ProductSpace.split_cover
#print axioms IU11121.ProductSpace.split_cover
#check IU11121.ProductSpace.sum_pos
#print axioms IU11121.ProductSpace.sum_pos
#check IU11121.ProductSpace.separated_lower
#print axioms IU11121.ProductSpace.separated_lower

-- IU11121InternalProduct
#print IU11121.ProductSpace.Construction
#print axioms IU11121.ProductSpace.Construction
#check IU11121.ProductSpace.internal_product
#print axioms IU11121.ProductSpace.internal_product
#check IU11121.ProductSpace.common_ground
#print axioms IU11121.ProductSpace.common_ground
