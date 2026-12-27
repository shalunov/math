import IU891TimedRealization

/-! Named signatures and transitive axiom reports for the scoped results. -/
set_option autoImplicit false
set_option pp.proofs false

#check @IU891.Timed.mem_coherence
#print axioms IU891.Timed.mem_coherence
#check @IU891.Timed.sum_iff
#print axioms IU891.Timed.sum_iff
#check @IU891.Timed.ratio_iff
#print axioms IU891.Timed.ratio_iff
#check @IU891.Timed.rat_iff
#print axioms IU891.Timed.rat_iff
#check @IU891.Timed.unit_cut
#print axioms IU891.Timed.unit_cut
#check @IU891.Timed.sum_cut
#print axioms IU891.Timed.sum_cut
#check @IU891.Timed.power_value
#print axioms IU891.Timed.power_value
#check @IU891.Timed.cylinder_mass
#print axioms IU891.Timed.cylinder_mass
#check @IU891.CoinLimits.split
#print axioms IU891.CoinLimits.split
#check @IU891.CoinLimits.mono
#print axioms IU891.CoinLimits.mono
#check @IU891.CoinLimits.continuity
#print axioms IU891.CoinLimits.continuity
#check @IU891.Timed.lower_iff
#print axioms IU891.Timed.lower_iff
#check @IU891.Timed.positive_iff
#print axioms IU891.Timed.positive_iff
#check @IU891.Timed.as_probability
#print axioms IU891.Timed.as_probability
#check @IU891.Timed.fair_law
#print axioms IU891.Timed.fair_law
#check @IU891.Timed.app_get
#print axioms IU891.Timed.app_get
#check @IU891.Timed.two_bit
#print axioms IU891.Timed.two_bit
#check @IU891.Timed.binary_mem
#print axioms IU891.Timed.binary_mem
#check @IU891.Timed.graph_cantor
#print axioms IU891.Timed.graph_cantor
#check @IU891.Timed.seq_map
#print axioms IU891.Timed.seq_map
#check @IU891.Timed.seq_union
#print axioms IU891.Timed.seq_union
#check @IU891.Timed.cyl_iff
#print axioms IU891.Timed.cyl_iff
#check @IU891.Timed.as_cylinder
#print axioms IU891.Timed.as_cylinder
#check @IU891.Timed.family_base
#print axioms IU891.Timed.family_base
#check @IU891.Timed.as_sigma
#print axioms IU891.Timed.as_sigma
#check @IU891.Timed.borel_iff
#print axioms IU891.Timed.borel_iff
#check @IU891.Timed.borels
#print axioms IU891.Timed.borels
#check @IU891.RandomSection.enum
#print axioms IU891.RandomSection.enum
#check @IU891.RandomSection.enum_degree
#print axioms IU891.RandomSection.enum_degree
#check @IU891.RandomSection.enum_all
#print axioms IU891.RandomSection.enum_all
#check @IU891.RandomSection.enumV
#print axioms IU891.RandomSection.enumV
#check @IU891.RandomSection.pull
#print axioms IU891.RandomSection.pull
#check @IU891.RandomSection.pull_join
#print axioms IU891.RandomSection.pull_join
#check @IU891.RandomSection.pull_fiber
#print axioms IU891.RandomSection.pull_fiber
#check @IU891.RandomSection.oddV
#print axioms IU891.RandomSection.oddV
#check @IU891.RandomSection.pullV
#print axioms IU891.RandomSection.pullV
#check @IU891.RandomSection.eval
#print axioms IU891.RandomSection.eval
#check @IU891.RandomSection.eval_rel
#print axioms IU891.RandomSection.eval_rel
#check @IU891.RandomSection.selector
#print axioms IU891.RandomSection.selector
#check @IU891.Timed.responses
#print axioms IU891.Timed.responses
#check @IU891.Timed.responses_map
#print axioms IU891.Timed.responses_map
#check @IU891.Timed.responses_get
#print axioms IU891.Timed.responses_get
#check @IU891.Timed.agree_past
#print axioms IU891.Timed.agree_past
#check @IU891.Timed.first_strategy
#print axioms IU891.Timed.first_strategy
#check @IU891.Timed.second_strategy
#print axioms IU891.Timed.second_strategy
#check @IU891.Timed.timed_ad
#print axioms IU891.Timed.timed_ad
#check @IU891.Timed.bit_mem
#print axioms IU891.Timed.bit_mem
#check @IU891.Timed.graph_real
#print axioms IU891.Timed.graph_real
#check @IU891.Timed.sub_agrees
#print axioms IU891.Timed.sub_agrees
#check @IU891.Timed.missed
#print axioms IU891.Timed.missed
#check @IU891.Timed.missed_spec
#print axioms IU891.Timed.missed_spec
#check @IU891.Timed.missed_nowhere
#print axioms IU891.Timed.missed_nowhere
#check @IU891.Timed.avoided
#print axioms IU891.Timed.avoided
#check @IU891.Timed.histories
#print axioms IU891.Timed.histories
#check @IU891.Timed.sectionAt
#print axioms IU891.Timed.sectionAt
#check @IU891.Timed.eligible
#print axioms IU891.Timed.eligible
#check @IU891.Timed.eligible_read
#print axioms IU891.Timed.eligible_read
#check @IU891.Timed.target_event
#print axioms IU891.Timed.target_event
#check @IU891.Timed.random_in_category_obstruction
#print axioms IU891.Timed.random_in_category_obstruction
#check @IU891.Timed.ordered
#print axioms IU891.Timed.ordered
#check @IU891.Timed.op_iff
#print axioms IU891.Timed.op_iff
#check @IU891.Timed.get_iff
#print axioms IU891.Timed.get_iff
#check @IU891.Timed.get_read
#print axioms IU891.Timed.get_read
#check @IU891.Timed.read_at
#print axioms IU891.Timed.read_at
#check @IU891.Timed.map_iff
#print axioms IU891.Timed.map_iff
#check @IU891.Timed.map_graph
#print axioms IU891.Timed.map_graph
#check @IU891.Timed.graph_map
#print axioms IU891.Timed.graph_map
#check @IU891.Timed.get_graph
#print axioms IU891.Timed.get_graph
#check @IU891.Timed.same_iff
#print axioms IU891.Timed.same_iff
#check @IU891.Timed.payoff_typed
#print axioms IU891.Timed.payoff_typed
#check @IU891.Timed.payoff_iff
#print axioms IU891.Timed.payoff_iff
#check @IU891.Timed.escaped
#print axioms IU891.Timed.escaped
#check @IU891.Timed.escaped_mem
#print axioms IU891.Timed.escaped_mem
#check @IU891.Timed.escaped_sub
#print axioms IU891.Timed.escaped_sub
#check @IU891.Timed.badAt
#print axioms IU891.Timed.badAt
#check @IU891.Timed.badAt_spec
#print axioms IU891.Timed.badAt_spec
#check @IU891.Timed.badAtV
#print axioms IU891.Timed.badAtV
#check @IU891.Timed.one_exception
#print axioms IU891.Timed.one_exception
#check @IU891.Timed.joint_bound
#print axioms IU891.Timed.joint_bound
#check @IU891.Timed.outside_three
#print axioms IU891.Timed.outside_three
#check @IU891.Timed.obstruct
#print axioms IU891.Timed.obstruct
#check @IU891.Timed.schedule
#print axioms IU891.Timed.schedule
#check @IU891.Timed.schedule_read
#print axioms IU891.Timed.schedule_read
#check @IU891.Timed.scheduled
#print axioms IU891.Timed.scheduled
#check @IU891.Timed.inputAt
#print axioms IU891.Timed.inputAt
#check @IU891.Timed.inputV
#print axioms IU891.Timed.inputV
#check @IU891.Timed.input_mem
#print axioms IU891.Timed.input_mem
#check @IU891.Timed.replay
#print axioms IU891.Timed.replay
#check @IU891.Timed.replayV
#print axioms IU891.Timed.replayV
#check @IU891.Timed.replay_read
#print axioms IU891.Timed.replay_read
#check @IU891.Timed.replay_at
#print axioms IU891.Timed.replay_at
#check @IU891.Timed.replay_empty
#print axioms IU891.Timed.replay_empty
#check @IU891.Timed.replay_child
#print axioms IU891.Timed.replay_child
#check @IU891.Timed.replay_step
#print axioms IU891.Timed.replay_step
#check @IU891.Timed.accepted_child
#print axioms IU891.Timed.accepted_child
#check @IU891.Timed.accepted_history
#print axioms IU891.Timed.accepted_history
#check @IU891.Timed.realized_obstruction
#print axioms IU891.Timed.realized_obstruction
#check @IU891.Timed.passed
#print axioms IU891.Timed.passed
#check @IU891.Timed.passed_spec
#print axioms IU891.Timed.passed_spec
#check @IU891.Timed.passed_root
#print axioms IU891.Timed.passed_root
#check @IU891.Timed.passed_end
#print axioms IU891.Timed.passed_end
#check @IU891.Timed.child_exists
#print axioms IU891.Timed.child_exists
#check @IU891.Timed.missed_child
#print axioms IU891.Timed.missed_child
#check @IU891.Timed.random_miss
#print axioms IU891.Timed.random_miss
#check @IU891.Timed.category_step
#print axioms IU891.Timed.category_step
#check @IU891.Timed.update
#print axioms IU891.Timed.update
#check @IU891.Timed.past
#print axioms IU891.Timed.past
#check @IU891.Timed.answer
#print axioms IU891.Timed.answer
#check @IU891.Timed.update_step
#print axioms IU891.Timed.update_step
#check @IU891.Timed.pastV
#print axioms IU891.Timed.pastV
#check @IU891.Timed.answerV
#print axioms IU891.Timed.answerV
#check @IU891.Timed.past_inside
#print axioms IU891.Timed.past_inside
#check @IU891.Timed.answer_inside
#print axioms IU891.Timed.answer_inside
#check @IU891.Timed.past_agree
#print axioms IU891.Timed.past_agree
#check @IU891.Timed.first_obeys
#print axioms IU891.Timed.first_obeys
#check @IU891.Timed.second_obeys
#print axioms IU891.Timed.second_obeys
#check @IU891.Timed.reader
#print axioms IU891.Timed.reader
#check @IU891.Timed.readerV
#print axioms IU891.Timed.readerV
#check @IU891.Timed.reader_eq
#print axioms IU891.Timed.reader_eq
#check @IU891.Timed.agreesOn
#print axioms IU891.Timed.agreesOn
#check @IU891.Timed.goodCode
#print axioms IU891.Timed.goodCode
#check @IU891.Timed.evalV
#print axioms IU891.Timed.evalV
#check @IU891.Timed.goodCodeD
#print axioms IU891.Timed.goodCodeD
#check @IU891.Timed.good_exists
#print axioms IU891.Timed.good_exists
#check @IU891.Timed.point
#print axioms IU891.Timed.point
#check @IU891.Timed.pointV
#print axioms IU891.Timed.pointV
#check @IU891.Timed.captures
#print axioms IU891.Timed.captures
#check @IU891.Timed.errorSet
#print axioms IU891.Timed.errorSet
#check @IU891.Timed.error_mem
#print axioms IU891.Timed.error_mem
#check @IU891.Timed.error_meager
#print axioms IU891.Timed.error_meager
#check @IU891.Timed.levelSet
#print axioms IU891.Timed.levelSet
#check @IU891.Timed.level_mem
#print axioms IU891.Timed.level_mem
#check @IU891.Timed.diffuse
#print axioms IU891.Timed.diffuse
#check @IU891.Timed.level_meager
#print axioms IU891.Timed.level_meager
#check @IU891.Timed.point_meager
#print axioms IU891.Timed.point_meager
#check @IU891.Timed.cross_product
#print axioms IU891.Timed.cross_product
#check @IU891.Timed.arrow_power
#print axioms IU891.Timed.arrow_power
#check @IU891.Timed.assigned
#print axioms IU891.Timed.assigned
#check @IU891.Timed.value
#print axioms IU891.Timed.value
#check @IU891.Timed.test
#print axioms IU891.Timed.test
#check @IU891.Timed.bank
#print axioms IU891.Timed.bank
#check @IU891.Timed.valueV
#print axioms IU891.Timed.valueV
#check @IU891.Timed.testV
#print axioms IU891.Timed.testV
#check @IU891.Timed.test_map
#print axioms IU891.Timed.test_map
#check @IU891.Timed.bank_map
#print axioms IU891.Timed.bank_map
#check @IU891.Timed.bank_entry
#print axioms IU891.Timed.bank_entry
#check @IU891.Timed.test_eval
#print axioms IU891.Timed.test_eval
#check @IU891.Timed.test_thin
#print axioms IU891.Timed.test_thin
#check @IU891.Timed.bank_hits
#print axioms IU891.Timed.bank_hits
#check @IU891.Timed.two_eq
#print axioms IU891.Timed.two_eq
#check @IU891.Timed.two_binary
#print axioms IU891.Timed.two_binary
#check @IU891.Timed.cantor_iff
#print axioms IU891.Timed.cantor_iff
#check @IU891.Timed.short_exists
#print axioms IU891.Timed.short_exists
#check @IU891.Timed.extend_short
#print axioms IU891.Timed.extend_short
#check @IU891.Timed.word_extends
#print axioms IU891.Timed.word_extends
#check @IU891.Timed.prefix_read
#print axioms IU891.Timed.prefix_read
#check @IU891.Timed.structureOf
#print axioms IU891.Timed.structureOf
#check @IU891.Timed.toHistory
#print axioms IU891.Timed.toHistory
#check @IU891.Timed.expansion
#print axioms IU891.Timed.expansion
#check @IU891.Timed.in_eq
#print axioms IU891.Timed.in_eq
#check @IU891.Timed.unary
#print axioms IU891.Timed.unary
#check @IU891.Timed.slots
#print axioms IU891.Timed.slots
#check @IU891.Timed.binary
#print axioms IU891.Timed.binary
#check @IU891.Timed.empty_eq
#print axioms IU891.Timed.empty_eq
#check @IU891.Timed.succ_eq
#print axioms IU891.Timed.succ_eq
#check @IU891.Timed.omega
#print axioms IU891.Timed.omega
#check @IU891.Timed.zf
#print axioms IU891.Timed.zf

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.timed_ad

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.fair_law

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.random_in_category_obstruction

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Timed.realized_obstruction
