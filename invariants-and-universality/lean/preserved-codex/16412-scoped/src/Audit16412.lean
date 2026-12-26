import CohenSpectrum16412

/-! Re-import the compiled modules and expose the original interfaces,
the complete statement and the transitive dependencies of each step. -/

set_option format.width 150
open InvariantsUniversality InvariantsUniversality.CohenSpectrum
open IU.Root.Ch17.JointGroups

#check OmittedGroup.locally_finite_group_omitted_by_small_list
#check OmittedGroup.one_central_element_killed_by_small_receivers
#check ClassTwo.commutator_in_center
#check quotientCodeRange_card
#check quotientCodeRepresentative_isom
#check ModelHistory.singleton_amalgamates
#check ModelHistory.Family.smallHistoryModel
#check ModelHistory.Singleton_preserves_formula
#print IU1637Cohen.AddPoset
#print GroundTrace
#print SubsetName
#print GenericExtension
#print CohenExtension
#print HostCount
#print groupNumber
#print allGroups
#print primeGuests
#print OmittedGroup.GroupLocallyFinite
#print ExponentDivides
#print uAll
#print uPrime
#check printed_16412_exact_spectrum

#print axioms ModelHistory.successorGuestHost
#print axioms ModelHistory.cohenSmallHost
#print axioms tableCover
#print axioms padHosts
#print axioms one_host
#print axioms hostCount_pos
#print axioms least_small
#print axioms cof_at_K
#print axioms singular_at_K
#print axioms trivial_prime_guest
#print axioms lower_of_omission
#print axioms large_lower
#print axioms table_upper
#print axioms least_groupNumber
#print axioms subsetName_count
#print axioms GenericExtension.subset_count
#print axioms GenericExtension.subset_bound
#print axioms addPoset_le
#print axioms CohenExtension.two_power_le
#print axioms CohenExtension.two_power_eq
#print axioms least_large
#print axioms branch_cases
#print axioms least_spectrum
#print axioms printed_16412_exact_spectrum
