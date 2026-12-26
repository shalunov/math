import FixedCardinalConsistency
import NativePositive
import NativeContrast
import NativePreservation

/-! Signature and axiom checks for §16.4.10. -/
set_option autoImplicit false
set_option warningAsError true

open InvariantsUniversality.OmittedGroup

#check InvariantsUniversality.OmittedGraph.binary_host_omits_bipartite_graph
#check one_central_element_killed_by_small_receivers
#check locally_finite_group_omitted_by_small_list
#check Metric.singular_continuum_discrete_omission
#check InvariantsUniversality.ModelHistory.metricUniversal_exact_weight
#check Metric.compatible_biInvariant_metric
#check Metric.douchaAt_of_power
#check fixedK_positive
#check fixedK_negative
#check fixedK_discrete_omission
#check fixedAdd_ccc
#check fixedAdd_card
#check fixedAdd_real_comparisons
#check fixedAdd_preserves_cardinality
#check fixedAdd_preserves_cofinality
#check IU16410.generic_exists
#check IU16410.extension_continuum
#check IU16410.positive_both
#check IU16410.omitted_discrete
#check IU16410.negative_both
#check IU16410.same_models
#check IU16410.fixed_cardinal_consistency_contrast

#print axioms InvariantsUniversality.OmittedGraph.binary_host_omits_bipartite_graph
#print axioms one_central_element_killed_by_small_receivers
#print axioms locally_finite_group_omitted_by_small_list
#print axioms Metric.singular_continuum_discrete_omission
#print axioms InvariantsUniversality.ModelHistory.metricUniversal_exact_weight
#print axioms Metric.compatible_biInvariant_metric
#print axioms Metric.douchaAt_of_power
#print axioms fixedK_positive
#print axioms fixedK_negative
#print axioms fixedK_discrete_omission
#print axioms fixedAdd_ccc
#print axioms fixedAdd_card
#print axioms fixedAdd_real_comparisons
#print axioms fixedAdd_preserves_cardinality
#print axioms fixedAdd_preserves_cofinality
#print axioms IU16410.generic_exists
#print axioms IU16410.extension_continuum
#print axioms IU16410.positive_both
#print axioms IU16410.omitted_discrete
#print axioms IU16410.negative_both
#print axioms IU16410.same_models
#print axioms IU16410.fixed_cardinal_consistency_contrast
