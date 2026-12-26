import IU157ModelCompanion

open FirstOrder FirstOrder.Language Cardinal
open IU.Root.Ch17.JointGroups
open IU.Root.Ch17.JointGroups.Boundary
open IU.Root.Ch17.JointGroups.Boundary.Olive

#print SemanticModelCompanion
#print BoundedIUModel
#print embeddingCover
#print elementaryCover
#print embeddingNumber
#print elementaryNumber
#print classOf
#print StrongQF
#print WeakFO
#print CompanionClaims
#print CompanionConclusion
#check @SemanticModelCompanion.covers
#check @companion_universality_number
#check @SemanticModelCompanion.existentialEquivalents
#check @Olive.interval_identity_test
#check @Olive.companion_strong
#check @Olive.companion_no_weak
#check @Olive.model_companion_interval_test
#print axioms SemanticModelCompanion.covers
#print axioms companion_universality_number
#print axioms SemanticModelCompanion.existentialEquivalents
#print axioms Olive.interval_identity_test
#print axioms Olive.companion_strong
#print axioms Olive.companion_no_weak
#print axioms Olive.model_companion_interval_test
