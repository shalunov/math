import IU225FiniteCertSound
open IU16410 IU823FO IU225.PackedProgram IU225.FiniteCert
set_option autoImplicit false
universe u
#check @instruction_code
#check @computes_instruction
#check @Tests.allBelow
#check @tests_checks
#check @checks_unique
#check @checks_agrees_result
#check @checks_prefix
#check @one_slot_certificate
#print axioms IU225.PackedProgram.opcode_pack
#print axioms IU225.PackedProgram.instruction_code
#print axioms IU225.PackedProgram.computes_instruction
#print axioms IU225.PackedProgram.Tests.allBelow
#print axioms IU225.FiniteCert.tests_rule
#print axioms IU225.FiniteCert.tests_valid
#print axioms IU225.FiniteCert.tests_checks
#print axioms IU225.FiniteCert.valid_outputs_unique
#print axioms IU225.FiniteCert.checks_unique
#print axioms IU225.FiniteCert.valid_agrees_execution
#print axioms IU225.FiniteCert.checks_agrees_result
#print axioms IU225.FiniteCert.checks_prefix
#print axioms IU225.FiniteCert.one_slot_certificate
