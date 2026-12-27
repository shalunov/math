import IU225RelativePrefix
open IU16410 IU823FO
open IU225.RelativePrefix
set_option autoImplicit false
universe u
variable {M : Model.{u}}
#check (relative_hit_tail_iff :
  ∀ (b c r t : Real M) (n : N M),
    (∀ i, n ≤ i → bit r i = bit t i) →
      (TLe c (join b r) ↔ TLe c (join b t)))
#check (contains_prefix_iff :
  ∀ (b c : Real M),
    (∃ (r : Real M) (n : N M), ∀ t : Real M,
      (∀ i, i < n → bit t i = bit r i) → TLe c (join b t)) ↔ TLe c b)
#print axioms IU225.RelativePrefix.replacePrefix
#print axioms IU225.RelativePrefix.replacePrefix_computes
#print axioms IU225.RelativePrefix.replacePrefix_bits
#print axioms IU225.RelativePrefix.tle_of_tail
#print axioms IU225.RelativePrefix.relative_hit_tail_iff
#print axioms IU225.RelativePrefix.low_in_each_prefix
#print axioms IU225.RelativePrefix.contains_prefix_iff
