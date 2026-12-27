import IU891FailureCode

/-! The actual declarations and their full transitive axiom dependencies. -/
set_option autoImplicit false
set_option pp.proofs false

#check @IU891.Ordered.sectionComputes
#print axioms IU891.Ordered.sectionComputes
#check @IU891.Ordered.sectionComputes_definable
#print axioms IU891.Ordered.sectionComputes_definable
#check @IU891.Ordered.avoids_computed_rows
#print axioms IU891.Ordered.avoids_computed_rows
#check @IU891.Ordered.lostRow_of_noComputedInput
#print axioms IU891.Ordered.lostRow_of_noComputedInput
#check @IU891.Ordered.failureCode_of_noComputedInput
#print axioms IU891.Ordered.failureCode_of_noComputedInput

set_option pp.universes true in
set_option pp.explicit true in
#check @IU891.Ordered.failureCode_of_noComputedInput
