import IU11121ExactProduct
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
#print IU11121.Positive
#print IU11121.Pre
#print IU11121.Meas
#print IU11121.RandomOver
#print IU11121.ProductSpace.N
#print IU11121.ProductSpace.N.val
#print IU11121.ProductSpace.Space
#print IU11121.ProductSpace.Basic
#print IU11121.ProductSpace.Algebra
#print IU11121.ProductSpace.Factor
#print IU11121.ProductSpace.Local
#print IU11121.ProductSpace.Premeasure
#print IU11121.ProductSpace.Score
#print IU11121.ProductSpace.Ledger
#print IU11121.ProductSpace.Covers
#print IU11121.ProductSpace.Exceeds
#print IU11121.ProductSpace.Above
#print IU11121.ProductSpace.OuterLow
#print IU11121.ProductSpace.Outer
#print IU11121.ProductSpace.ExtensionMap
#print IU11121.ProductSpace.Opens
#print IU11121.ProductSpace.Construction
#check IU11121.Extension.native_product
#check IU11121.Extension.native_reduction
#check IU16410.ZFCModel.iterate
#check IU16410.ZFCModel.induct
#check IU11121.ProductSpace.internal_product
#check IU11121.ProductSpace.sequence_readout
#check IU11121.ProductSpace.common
#check IU11121.ProductSpace.factor_algebra
#check IU11121.ProductSpace.separated_lower
#check IU11121.ProductSpace.diagonal
#check IU11121.ProductSpace.simultaneous_approx
#check IU11121.ProductSpace.upper_approx

-- IU11121Grid
#check IU11121.ProductSpace.next_val
#print axioms IU11121.ProductSpace.next_val
#check IU11121.ProductSpace.step_le
#print axioms IU11121.ProductSpace.step_le
#check IU11121.ProductSpace.next_pos
#print axioms IU11121.ProductSpace.next_pos
#check IU11121.ProductSpace.ge_one
#print axioms IU11121.ProductSpace.ge_one
#print IU11121.ProductSpace.Grid
#print axioms IU11121.ProductSpace.Grid
#check IU11121.ProductSpace.dGrid
#print axioms IU11121.ProductSpace.dGrid
#check IU11121.ProductSpace.grid_exists
#print axioms IU11121.ProductSpace.grid_exists
#print IU11121.ProductSpace.idx
#print axioms IU11121.ProductSpace.idx
#check IU11121.ProductSpace.idx_spec
#print axioms IU11121.ProductSpace.idx_spec
#check IU11121.ProductSpace.shifted_bound
#print axioms IU11121.ProductSpace.shifted_bound

-- IU11121GridOrder
#check IU11121.ProductSpace.frac_pos_left
#print axioms IU11121.ProductSpace.frac_pos_left
#check IU11121.ProductSpace.below_grid
#print axioms IU11121.ProductSpace.below_grid
#check IU11121.ProductSpace.over_grid
#print axioms IU11121.ProductSpace.over_grid
#check IU11121.ProductSpace.fraction_lower
#print axioms IU11121.ProductSpace.fraction_lower
#check IU11121.ProductSpace.fraction_bound
#print axioms IU11121.ProductSpace.fraction_bound
#check IU11121.ProductSpace.below_max
#print axioms IU11121.ProductSpace.below_max
#check IU11121.ProductSpace.idx_mono
#print axioms IU11121.ProductSpace.idx_mono
#check IU11121.ProductSpace.grid_eq
#print axioms IU11121.ProductSpace.grid_eq
#check IU11121.ProductSpace.idx_zero
#print axioms IU11121.ProductSpace.idx_zero
#check IU11121.ProductSpace.rescale
#print axioms IU11121.ProductSpace.rescale
#check IU11121.ProductSpace.gap_scale
#print axioms IU11121.ProductSpace.gap_scale

-- IU11121SumBounds
#print IU11121.ProductSpace.PlusWitness
#print axioms IU11121.ProductSpace.PlusWitness
#check IU11121.ProductSpace.operand
#print axioms IU11121.ProductSpace.operand
#check IU11121.ProductSpace.witness_bound
#print axioms IU11121.ProductSpace.witness_bound
#check IU11121.ProductSpace.grid_element
#print axioms IU11121.ProductSpace.grid_element
#check IU11121.ProductSpace.grid_witness
#print axioms IU11121.ProductSpace.grid_witness
#check IU11121.ProductSpace.sum_grid
#print axioms IU11121.ProductSpace.sum_grid

-- IU11121Rescale
#check IU11121.ProductSpace.grid_bridge
#print axioms IU11121.ProductSpace.grid_bridge
#check IU11121.ProductSpace.reflects_grid
#print axioms IU11121.ProductSpace.reflects_grid
#check IU11121.ProductSpace.reflect_sub
#print axioms IU11121.ProductSpace.reflect_sub
#check IU11121.ProductSpace.small_eq
#print axioms IU11121.ProductSpace.small_eq
#check IU11121.ProductSpace.witness_to_cut
#print axioms IU11121.ProductSpace.witness_to_cut

-- IU11121GridAdd
#check IU11121.ProductSpace.grid_sum
#print axioms IU11121.ProductSpace.grid_sum
#print IU11121.ProductSpace.Data
#print axioms IU11121.ProductSpace.Data
#print IU11121.ProductSpace.cost
#print axioms IU11121.ProductSpace.cost
#check IU11121.ProductSpace.Data.field
#print axioms IU11121.ProductSpace.Data.field
#check IU11121.ProductSpace.Data.open_event
#print axioms IU11121.ProductSpace.Data.open_event
#check IU11121.ProductSpace.Data.sub
#print axioms IU11121.ProductSpace.Data.sub
#check IU11121.ProductSpace.Data.cut
#print axioms IU11121.ProductSpace.Data.cut
#check IU11121.ProductSpace.Data.mono
#print axioms IU11121.ProductSpace.Data.mono
#check IU11121.ProductSpace.Data.cm
#print axioms IU11121.ProductSpace.Data.cm
#check IU11121.ProductSpace.Data.empty
#print axioms IU11121.ProductSpace.Data.empty
#check IU11121.ProductSpace.Data.null
#print axioms IU11121.ProductSpace.Data.null
#check IU11121.ProductSpace.Data.diff
#print axioms IU11121.ProductSpace.Data.diff
#check IU11121.ProductSpace.Data.cup
#print axioms IU11121.ProductSpace.Data.cup
#check IU11121.ProductSpace.Data.same
#print axioms IU11121.ProductSpace.Data.same

-- IU11121FiniteCap
#check IU11121.ProductSpace.inter_field
#print axioms IU11121.ProductSpace.inter_field
#check IU11121.ProductSpace.cap_maps
#print axioms IU11121.ProductSpace.cap_maps
#check IU11121.ProductSpace.cap_maps_un
#print axioms IU11121.ProductSpace.cap_maps_un
#check IU11121.ProductSpace.Data.cap
#print axioms IU11121.ProductSpace.Data.cap
#check IU11121.ProductSpace.Data.local_add
#print axioms IU11121.ProductSpace.Data.local_add
#check IU11121.ProductSpace.Data.field_mod
#print axioms IU11121.ProductSpace.Data.field_mod

-- IU11121OpenMod
#check IU11121.ProductSpace.Data.capture
#print axioms IU11121.ProductSpace.Data.capture
#check IU11121.ProductSpace.Data.open_mod
#print axioms IU11121.ProductSpace.Data.open_mod
#check IU11121.ProductSpace.Data.open_bound
#print axioms IU11121.ProductSpace.Data.open_bound
#print IU11121.ProductSpace.allowance
#print axioms IU11121.ProductSpace.allowance
#check IU11121.ProductSpace.Data.submod
#print axioms IU11121.ProductSpace.Data.submod
#check IU11121.ProductSpace.Data.union_bound
#print axioms IU11121.ProductSpace.Data.union_bound

-- IU11121Budget
#print IU11121.ProductSpace.precision
#print axioms IU11121.ProductSpace.precision
#check IU11121.ProductSpace.prec_pos
#print axioms IU11121.ProductSpace.prec_pos
#print IU11121.ProductSpace.Request
#print axioms IU11121.ProductSpace.Request
#check IU11121.ProductSpace.dRequest
#print axioms IU11121.ProductSpace.dRequest
#print IU11121.ProductSpace.requestValue
#print axioms IU11121.ProductSpace.requestValue
#check IU11121.ProductSpace.Data.requests
#print axioms IU11121.ProductSpace.Data.requests

-- IU11121Slack
#print IU11121.ProductSpace.debit
#print axioms IU11121.ProductSpace.debit
#check IU11121.ProductSpace.precision_loss
#print axioms IU11121.ProductSpace.precision_loss
#check IU11121.ProductSpace.Data.envelopes
#print axioms IU11121.ProductSpace.Data.envelopes

-- IU11121Telescoping
#print IU11121.ProductSpace.Budget
#print axioms IU11121.ProductSpace.Budget
#check IU11121.ProductSpace.budget_step
#print axioms IU11121.ProductSpace.budget_step
#check IU11121.ProductSpace.budget_first
#print axioms IU11121.ProductSpace.budget_first
#check IU11121.ProductSpace.budget_total
#print axioms IU11121.ProductSpace.budget_total
#check IU11121.ProductSpace.budget_round
#print axioms IU11121.ProductSpace.budget_round

-- IU11121Charge
#print IU11121.ProductSpace.Charge
#print axioms IU11121.ProductSpace.Charge
#check IU11121.ProductSpace.dCharge
#print axioms IU11121.ProductSpace.dCharge
#check IU11121.ProductSpace.charge_iff
#print axioms IU11121.ProductSpace.charge_iff
#print IU11121.ProductSpace.Joined
#print axioms IU11121.ProductSpace.Joined
#check IU11121.ProductSpace.joined_iff
#print axioms IU11121.ProductSpace.joined_iff
#check IU11121.ProductSpace.joined_first
#print axioms IU11121.ProductSpace.joined_first
#check IU11121.ProductSpace.joined_succ
#print axioms IU11121.ProductSpace.joined_succ

-- IU11121Prefixes
#print IU11121.ProductSpace.GoodPrefix
#print axioms IU11121.ProductSpace.GoodPrefix
#check IU11121.ProductSpace.dGood
#print axioms IU11121.ProductSpace.dGood
#print IU11121.ProductSpace.BoundAt
#print axioms IU11121.ProductSpace.BoundAt
#print IU11121.ProductSpace.CloseCovers
#print axioms IU11121.ProductSpace.CloseCovers
#check IU11121.ProductSpace.Data.good_iff
#print axioms IU11121.ProductSpace.Data.good_iff
#check IU11121.ProductSpace.Data.advance
#print axioms IU11121.ProductSpace.Data.advance
#check IU11121.ProductSpace.Data.all_prefixes
#print axioms IU11121.ProductSpace.Data.all_prefixes

-- IU11121Continuity
#check IU11121.ProductSpace.omitted
#print axioms IU11121.ProductSpace.omitted
#check IU11121.ProductSpace.Data.prefix_cost
#print axioms IU11121.ProductSpace.Data.prefix_cost
#check IU11121.ProductSpace.Data.close_stage
#print axioms IU11121.ProductSpace.Data.close_stage
#check IU11121.ProductSpace.Data.continuous
#print axioms IU11121.ProductSpace.Data.continuous

-- IU11121Test
#print IU11121.ProductSpace.Clean
#print axioms IU11121.ProductSpace.Clean
#print IU11121.ProductSpace.Test
#print axioms IU11121.ProductSpace.Test
#check IU11121.ProductSpace.dAdd
#print axioms IU11121.ProductSpace.dAdd
#check IU11121.ProductSpace.dTest
#print axioms IU11121.ProductSpace.dTest
#check IU11121.ProductSpace.pieces_union
#print axioms IU11121.ProductSpace.pieces_union
#check IU11121.ProductSpace.Data.test_iff
#print axioms IU11121.ProductSpace.Data.test_iff
#check IU11121.ProductSpace.Data.test_family
#print axioms IU11121.ProductSpace.Data.test_family
#check IU11121.ProductSpace.Data.clean_of
#print axioms IU11121.ProductSpace.Data.clean_of
#check IU11121.ProductSpace.Data.clean_bound
#print axioms IU11121.ProductSpace.Data.clean_bound

-- IU11121CleanBoolean
#check IU11121.ProductSpace.Data.clean_field
#print axioms IU11121.ProductSpace.Data.clean_field
#check IU11121.ProductSpace.Data.clean_compl
#print axioms IU11121.ProductSpace.Data.clean_compl
#check IU11121.ProductSpace.Data.clean_join
#print axioms IU11121.ProductSpace.Data.clean_join
#check IU11121.ProductSpace.Data.clean_diff
#print axioms IU11121.ProductSpace.Data.clean_diff

-- IU11121Chains
#check IU11121.ProductSpace.prefix_maps
#print axioms IU11121.ProductSpace.prefix_maps
#check IU11121.ProductSpace.prefix_un
#print axioms IU11121.ProductSpace.prefix_un
#check IU11121.ProductSpace.map_widen
#print axioms IU11121.ProductSpace.map_widen
#check IU11121.ProductSpace.Data.reaches
#print axioms IU11121.ProductSpace.Data.reaches
#check IU11121.ProductSpace.Data.clean_increasing
#print axioms IU11121.ProductSpace.Data.clean_increasing

-- IU11121GroundMeasure
#check IU11121.ProductSpace.Data.clean_sigma
#print axioms IU11121.ProductSpace.Data.clean_sigma
#check IU11121.ProductSpace.Data.measurable
#print axioms IU11121.ProductSpace.Data.measurable
#check IU11121.ProductSpace.Data.additive
#print axioms IU11121.ProductSpace.Data.additive
#check IU11121.ProductSpace.Data.full
#print axioms IU11121.ProductSpace.Data.full
#check IU11121.ProductSpace.Data.probability
#print axioms IU11121.ProductSpace.Data.probability
#check IU11121.ProductSpace.Construction.complete
#print axioms IU11121.ProductSpace.Construction.complete
#check IU11121.ProductSpace.fair_product
#print axioms IU11121.ProductSpace.fair_product

-- IU11121GenuineProduct
#print IU11121.ProductSpace.Randomized
#print axioms IU11121.ProductSpace.Randomized
#check IU11121.ProductSpace.random_product
#print axioms IU11121.ProductSpace.random_product
#check IU11121.ProductSpace.actual_random_over
#print axioms IU11121.ProductSpace.actual_random_over
#check IU11121.ProductSpace.product_indices
#print axioms IU11121.ProductSpace.product_indices
#check IU11121.ProductSpace.random_ground
#print axioms IU11121.ProductSpace.random_ground

-- IU11121CutClosure
#check IU11121.ProductSpace.dCut
#print axioms IU11121.ProductSpace.dCut
#check IU11121.ProductSpace.dPlusWitness
#print axioms IU11121.ProductSpace.dPlusWitness
#check IU11121.ProductSpace.zero_cut
#print axioms IU11121.ProductSpace.zero_cut
#check IU11121.ProductSpace.cut_bound
#print axioms IU11121.ProductSpace.cut_bound
#check IU11121.ProductSpace.lt_pos
#print axioms IU11121.ProductSpace.lt_pos
#check IU11121.ProductSpace.plus_set
#print axioms IU11121.ProductSpace.plus_set
#check IU11121.ProductSpace.plus_cut
#print axioms IU11121.ProductSpace.plus_cut
#check IU11121.ProductSpace.add_exists
#print axioms IU11121.ProductSpace.add_exists
#check IU11121.ProductSpace.add_mono
#print axioms IU11121.ProductSpace.add_mono

-- IU11121IndexedStep
#check IU11121.ProductSpace.indexed_step
#print axioms IU11121.ProductSpace.indexed_step

-- IU11121PartialSums
#print IU11121.ProductSpace.Totals
#print axioms IU11121.ProductSpace.Totals
#print IU11121.ProductSpace.Accumulate
#print axioms IU11121.ProductSpace.Accumulate
#check IU11121.ProductSpace.dAcc
#print axioms IU11121.ProductSpace.dAcc
#check IU11121.ProductSpace.all_cuts
#print axioms IU11121.ProductSpace.all_cuts
#print IU11121.ProductSpace.Prefixes
#print axioms IU11121.ProductSpace.Prefixes
#check IU11121.ProductSpace.Data.totals
#print axioms IU11121.ProductSpace.Data.totals
#check IU11121.ProductSpace.Data.prefixes
#print axioms IU11121.ProductSpace.Data.prefixes

-- IU11121DisjointParts
#check IU11121.ProductSpace.Prefixes.increasing
#print axioms IU11121.ProductSpace.Prefixes.increasing
#check IU11121.ProductSpace.Prefixes.read
#print axioms IU11121.ProductSpace.Prefixes.read
#check IU11121.ProductSpace.Prefixes.union
#print axioms IU11121.ProductSpace.Prefixes.union
#print IU11121.ProductSpace.Apart
#print axioms IU11121.ProductSpace.Apart
#check IU11121.ProductSpace.Prefixes.apart
#print axioms IU11121.ProductSpace.Prefixes.apart
#check IU11121.ProductSpace.Data.differences
#print axioms IU11121.ProductSpace.Data.differences
#check IU11121.ProductSpace.Data.prefix_charges
#print axioms IU11121.ProductSpace.Data.prefix_charges

-- IU11121CountableLaws
#check IU11121.ProductSpace.Prefixes.union_back
#print axioms IU11121.ProductSpace.Prefixes.union_back
#check IU11121.ProductSpace.Data.compare_totals
#print axioms IU11121.ProductSpace.Data.compare_totals
#check IU11121.ProductSpace.Data.countable_subadditive
#print axioms IU11121.ProductSpace.Data.countable_subadditive
#check IU11121.ProductSpace.Data.countable_additive
#print axioms IU11121.ProductSpace.Data.countable_additive
#check IU11121.ProductSpace.Data.series
#print axioms IU11121.ProductSpace.Data.series
#check IU11121.ProductSpace.Data.disjoint_readout
#print axioms IU11121.ProductSpace.Data.disjoint_readout

-- IU11121ExactProduct
#check IU11121.ProductSpace.Data.finite_subadditive
#print axioms IU11121.ProductSpace.Data.finite_subadditive
#check IU11121.ProductSpace.exact_product
#print axioms IU11121.ProductSpace.exact_product
