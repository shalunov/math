import FreeWordSigned16410
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU16410.FreeWord
#check @carrier
#check @normalize
#check @signed_word_inclusion
#print axioms dReduced
#print axioms dCode
#print axioms code_read
#print axioms carrier
#print axioms empty_map
#print axioms empty_code
#print axioms dPrefix
#print axioms prefix_of_reads
#print axioms prefix_unique
#print axioms append_map
#print axioms restrict_prefix
#print axioms reduced_prefix
#print axioms dCanCancel
#print axioms dStackUpdate
#print axioms dStep
#print axioms step_read
#print axioms reduced_append
#print axioms step_exists
#print axioms step_unique
#print axioms transition_table
#print axioms NormalScan.step
#print axioms normalize
#print axioms signed_exists
#print axioms Signed.involutive
#print axioms Signed.no_fixed
#print axioms Signed.subletters
#print axioms Signed.same_flip
#print axioms signed_subword
#print axioms signed_substep
#print axioms signed_word_inclusion
