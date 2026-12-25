import IUPrinted15127UnchangedGroupIdentities

open InvariantsUniversality.OneHornD8
open scoped Cardinal

#print SatisfiesActualD8GroupIdentities
#print SatisfiesActualElevenMaskHorn
#print ActualD8HornCarrier
#print ActualD8HornCoverFamily
#print ActualD8HornHostCosts
#print ActualD8PresentationCode
#print ActualD8PresentationWitness
#check actualD8PresentationHost_covers
#check actualD8Presentation_cost_exists_le
#check actualD8_single_Horn_keeps_same_group_identities
#print axioms actualD8PresentationHost_covers
#print axioms actualD8Presentation_cost_exists_le
#print axioms actualD8_single_Horn_keeps_same_group_identities
#print axioms IU.Root.Ch17.JointGroups.one_interval

universe u
-- Inspect the specialization of the verified upper bound using the supplied model equality.
#check (fun (hPower2 : (2:Cardinal.{u})^(ℵ_ (2:Ordinal.{u})) = ℵ_ (3:Ordinal.{u})) =>
  show ∃ c ∈ ActualD8HornHostCosts (ℵ_ (2:Ordinal.{u})), c ≤ ℵ_ (3:Ordinal.{u}) from
    hPower2 ▸ actualD8Presentation_cost_exists_le (ℵ_ (2:Ordinal.{u})) (Cardinal.aleph0_le_aleph _))
