import IU891UniformClient

/-! Named signatures and transitive axiom reports for the scoped results. -/
set_option autoImplicit false
set_option pp.proofs false

#check @IU891.Timed.Uniform.member
#print axioms IU891.Timed.Uniform.member
#check @IU891.Timed.Uniform.succ
#print axioms IU891.Timed.Uniform.succ
#check @IU891.Timed.Uniform.append_child
#print axioms IU891.Timed.Uniform.append_child
#check @IU891.Timed.Uniform.child_data
#print axioms IU891.Timed.Uniform.child_data
#check @IU891.Timed.Uniform.answer
#print axioms IU891.Timed.Uniform.answer
#check @IU891.Timed.Uniform.answerV
#print axioms IU891.Timed.Uniform.answerV
#check @IU891.Timed.Uniform.answer_bit
#print axioms IU891.Timed.Uniform.answer_bit
#check @IU891.Timed.Uniform.answer_read
#print axioms IU891.Timed.Uniform.answer_read
#check @IU891.Timed.Uniform.meet_two
#print axioms IU891.Timed.Uniform.meet_two
#check @IU891.Timed.uniform_eligible
#print axioms IU891.Timed.uniform_eligible
#check @IU891.Timed.Uniform.event
#print axioms IU891.Timed.Uniform.event
#check @IU891.Timed.Uniform.eventV
#print axioms IU891.Timed.Uniform.eventV
#check @IU891.Timed.Uniform.event_mem
#print axioms IU891.Timed.Uniform.event_mem
#check @IU891.Timed.Uniform.codes
#print axioms IU891.Timed.Uniform.codes
#check @IU891.Timed.Uniform.code_mem
#print axioms IU891.Timed.Uniform.code_mem
#check @IU891.Timed.Uniform.events
#print axioms IU891.Timed.Uniform.events
#check @IU891.Timed.Uniform.events_get
#print axioms IU891.Timed.Uniform.events_get
#check @IU891.Timed.Uniform.earlier_relation
#print axioms IU891.Timed.Uniform.earlier_relation
#check @IU891.Timed.Uniform.chosen
#print axioms IU891.Timed.Uniform.chosen
#check @IU891.Timed.Uniform.uniformAt
#print axioms IU891.Timed.Uniform.uniformAt
#check @IU891.Timed.Uniform.combine
#print axioms IU891.Timed.Uniform.combine
#check @IU891.Timed.Uniform.combineV
#print axioms IU891.Timed.Uniform.combineV
#check @IU891.Timed.Uniform.glued
#print axioms IU891.Timed.Uniform.glued
#check @IU891.Timed.Uniform.glued_map
#print axioms IU891.Timed.Uniform.glued_map
#check @IU891.Timed.Uniform.glued_read
#print axioms IU891.Timed.Uniform.glued_read
#check @IU891.Timed.Uniform.winners
#print axioms IU891.Timed.Uniform.winners
#check @IU891.Timed.Uniform.winners_mem
#print axioms IU891.Timed.Uniform.winners_mem
#check @IU891.Timed.Uniform.glue_step
#print axioms IU891.Timed.Uniform.glue_step
#check @IU891.Timed.Uniform.successor
#print axioms IU891.Timed.Uniform.successor
#check @IU891.Timed.Uniform.zero
#print axioms IU891.Timed.Uniform.zero
#check @IU891.Timed.passed_large
#print axioms IU891.Timed.passed_large
#check @IU891.Timed.Uniform.many_thin
#print axioms IU891.Timed.Uniform.many_thin
#check @IU891.Timed.Uniform.principle
#print axioms IU891.Timed.Uniform.principle
#check @IU891.Timed.Uniform.principleD
#print axioms IU891.Timed.Uniform.principleD
#check @IU891.Timed.Uniform.principle_iff
#print axioms IU891.Timed.Uniform.principle_iff
#check @IU891.Timed.Uniform.induction
#print axioms IU891.Timed.Uniform.induction
#check @IU891.Timed.fixed_prefix_uniform
#print axioms IU891.Timed.fixed_prefix_uniform
#check @IU891.Timed.Uniform.TotalOn
#print axioms IU891.Timed.Uniform.TotalOn
#check @IU891.Timed.Uniform.request
#print axioms IU891.Timed.Uniform.request
#check @IU891.Timed.Uniform.row_relation
#print axioms IU891.Timed.Uniform.row_relation
#check @IU891.Timed.Uniform.measureError
#print axioms IU891.Timed.Uniform.measureError
#check @IU891.Timed.Uniform.measure_error_mem
#print axioms IU891.Timed.Uniform.measure_error_mem
#check @IU891.Timed.Uniform.measure_small
#print axioms IU891.Timed.Uniform.measure_small
#check @IU891.Timed.Uniform.row_code
#print axioms IU891.Timed.Uniform.row_code
#check @IU891.Timed.Uniform.small_pair
#print axioms IU891.Timed.Uniform.small_pair
#check @IU891.Timed.Uniform.last_code
#print axioms IU891.Timed.Uniform.last_code

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.fixed_prefix_uniform

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.passed_large

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.uniform_eligible
