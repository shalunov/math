import Principal824
set_option warningAsError true
set_option pp.fullNames true
set_option pp.universes true
#print Brief824.ZF
#print Brief824.nat
#print Brief824.real
#print Brief824.step
#print Brief824.tle
#print Brief824.code
#print Brief824.eval
#print Brief824.I
#print Brief824.cone
#print Brief824.ideal
#print Brief824.codedMap
#print Brief824.Corollary824
#print Brief824.Abacus.computes
#print Brief824.UnionCode.Borel
#print Brief824.Word.allBasic
#print Brief824.Ordinary.assertion
#print Brief824.Run.witness
#print Brief824.Run.hit
#print Brief824.Tree.projection
#print Brief824.Rank.ranking
#print Brief824.Abacus.run
#print Brief824.Abacus.move
#print Brief824.UnionCode.plain
#print Brief824.UnionCode.accepts
#print Brief824.Word.cylinder
#print Brief824.Table.named
#print Brief824.Run.openAt
#print Brief824.Run.joint
#check Brief824.internal_transfer
#check Brief824.Abacus.run_iff
#check Brief824.Abacus.computes_iff
#check Brief824.UnionCode.plain_iff
#check Brief824.UnionCode.ranked
#check Brief824.Word.every_prefix
#check Brief824.Word.only_prefix
#check Brief824.Word.basic_exact
#check Brief824.Word.allBasic_iff
#check Brief824.Ordinary.statement_iff
#check Brief824.Approx.project_both
#check Brief824.Bad.compile
#check Brief824.Run.open_table
#check Brief824.Run.same_open
#check Brief824.Run.cone_graph
#check Brief824.Run.no_hit
#check Brief824.Run.diagonal_cone
#check Brief824.Run.section_cone
#check Brief824.Run.negative_cone
#check Brief824.Run.upward_diagonal
#check Brief824.Run.joint_projection
#check Brief824.Run.descend_upper
#check Brief824.restrict_ideal
#check Brief824.ideal_transfer
#check Brief824.Table.enumeration
#check Brief824.Table.rigid
#check Brief824.Table.requests
#check Brief824.Principal.per_program
#check Brief824.principal_borel
#check Brief824.ordinary_principal
#print axioms Brief824.ZF.tabulate
#print axioms Brief824.ZF.cell_app
#print axioms Brief824.ZF.zip
#print axioms Brief824.ZF.unzip
#print axioms Brief824.Abacus.same_height
#print axioms Brief824.Abacus.same_store
#print axioms Brief824.Abacus.build
#print axioms Brief824.Abacus.read
#print axioms Brief824.Abacus.all_mirrors
#print axioms Brief824.Abacus.F.pure_ok
#print axioms Brief824.Abacus.F.ht_ok
#print axioms Brief824.Abacus.F.mir_ok
#print axioms Brief824.Abacus.write_all
#print axioms Brief824.Abacus.read_all
#print axioms Brief824.Abacus.deterministic
#print axioms Brief824.Abacus.assemble
#print axioms Brief824.Abacus.disassemble
#print axioms Brief824.Abacus.blank_iff
#print axioms Brief824.Abacus.same_iff
#print axioms Brief824.Abacus.add_iff
#print axioms Brief824.Abacus.empty_iff
#print axioms Brief824.Abacus.step_iff
#print axioms Brief824.Abacus.start
#print axioms Brief824.Abacus.run_iff
#print axioms Brief824.Abacus.computes_iff
#print axioms Brief824.Abacus.absolute
#print axioms Brief824.Indexed.index
#print axioms Brief824.Indexed.pair_eq
#print axioms Brief824.Indexed.decompose
#print axioms Brief824.Indexed.numbers
#print axioms Brief824.Indexed.notbit
#print axioms Brief824.Indexed.set_by
#print axioms Brief824.Indexed.rel_by
#print axioms Brief824.Indexed.union
#print axioms Brief824.Indexed.raw
#print axioms Brief824.Indexed.diag
#print axioms Brief824.Indexed.tag
#print axioms Brief824.Indexed.flip
#print axioms Brief824.Indexed.tagged
#print axioms Brief824.Indexed.disc
#print axioms Brief824.Indexed.bothSet
#print axioms Brief824.Indexed.sectionIn
#print axioms Brief824.Indexed.lift_iff
#print axioms Brief824.Indexed.wf_iff
#print axioms Brief824.Indexed.WF.congr
#print axioms Brief824.Indexed.WF.sub
#print axioms Brief824.Indexed.wf_layout
#print axioms Brief824.Indexed.record
#print axioms Brief824.Indexed.readCode
#print axioms Brief824.UnionCode.rows_stored
#print axioms Brief824.UnionCode.stored_decode
#print axioms Brief824.UnionCode.taggedRow_iff
#print axioms Brief824.UnionCode.encode
#print axioms Brief824.UnionCode.unique
#print axioms Brief824.UnionCode.wiring_in
#print axioms Brief824.UnionCode.wiring_wf
#print axioms Brief824.UnionCode.output_wires
#print axioms Brief824.UnionCode.pos_wires
#print axioms Brief824.UnionCode.neg_wires
#print axioms Brief824.UnionCode.leaves
#print axioms Brief824.UnionCode.nor
#print axioms Brief824.UnionCode.emitted
#print axioms Brief824.UnionCode.opposite
#print axioms Brief824.UnionCode.hit
#print axioms Brief824.UnionCode.solution
#print axioms Brief824.UnionCode.compile
#print axioms Brief824.UnionCode.doubleTag
#print axioms Brief824.UnionCode.gate_ok
#print axioms Brief824.UnionCode.gateIn
#print axioms Brief824.UnionCode.expanded
#print axioms Brief824.UnionCode.main_row
#print axioms Brief824.UnionCode.other_row
#print axioms Brief824.UnionCode.recovered
#print axioms Brief824.UnionCode.plain_expand
#print axioms Brief824.UnionCode.to_plain
#print axioms Brief824.UnionCode.plain_iff
#print axioms Brief824.Indexed.compose_in
#print axioms Brief824.Indexed.in_graph
#print axioms Brief824.UnionCode.stored_subst
#print axioms Brief824.UnionCode.subst_wf
#print axioms Brief824.UnionCode.source_terms
#print axioms Brief824.UnionCode.bad_terms
#print axioms Brief824.UnionCode.output_term
#print axioms Brief824.UnionCode.substitute
#print axioms Brief824.UnionCode.conjunction
#print axioms Brief824.UnionCode.reindex
#print axioms Brief824.Word.mark0
#print axioms Brief824.Word.cons
#print axioms Brief824.Word.term_ok
#print axioms Brief824.Word.marks_in
#print axioms Brief824.Word.mark_table
#print axioms Brief824.Word.cover
#print axioms Brief824.Word.real_marks
#print axioms Brief824.Word.test_rel
#print axioms Brief824.Word.pos_rel
#print axioms Brief824.Word.neg_rel
#print axioms Brief824.Word.at_pair
#print axioms Brief824.Word.cylinder_spec
#print axioms Brief824.Word.bit_cover
#print axioms Brief824.Word.basic
#print axioms Brief824.Word.every_prefix
#print axioms Brief824.Word.only_prefix
#print axioms Brief824.Word.anyOf
#print axioms Brief824.UnionCode.ranked
#print axioms Brief824.UnionCode.diagonal_plain
#print axioms Brief824.UnionCode.diagonal_accepts
#print axioms Brief824.UnionCode.one_input
#print axioms Brief824.Word.image
#print axioms Brief824.Word.allBasic_iff
#print axioms Brief824.Word.basic_exact
#print axioms Brief824.Ordinary.eventually_iff
#print axioms Brief824.Ordinary.ideal_iff
#print axioms Brief824.Ordinary.assertion_iff
#print axioms Brief824.Ordinary.statement_iff
#print axioms Brief824.Approx.dictionary
#print axioms Brief824.Approx.upward
#print axioms Brief824.Approx.select
#print axioms Brief824.Approx.build
#print axioms Brief824.Approx.enlarge
#print axioms Brief824.Approx.uniform
#print axioms Brief824.Approx.next
#print axioms Brief824.Approx.path_of_sat
#print axioms Brief824.Approx.inductionNat
#print axioms Brief824.Approx.high
#print axioms Brief824.Approx.later
#print axioms Brief824.Approx.limit
#print axioms Brief824.Approx.together
#print axioms Brief824.Approx.sat_of_path
#print axioms Brief824.Approx.projection
#print axioms Brief824.Approx.bounded
#print axioms Brief824.Approx.lift_extend
#print axioms Brief824.Approx.lift_graph
#print axioms Brief824.Approx.project_both
#print axioms Brief824.Approx.same
#print axioms Brief824.Bad.switch
#print axioms Brief824.Bad.tagSet
#print axioms Brief824.Bad.pins
#print axioms Brief824.Bad.links
#print axioms Brief824.Bad.system
#print axioms Brief824.Bad.first
#print axioms Brief824.Bad.prescription
#print axioms Brief824.Bad.second
#print axioms Brief824.Bad.read
#print axioms Brief824.Bad.solution_example
#print axioms Brief824.Bad.respects
#print axioms Brief824.Bad.specific_solution
#print axioms Brief824.Bad.example_solution
#print axioms Brief824.Bad.exact_test
#print axioms Brief824.Bad.onto
#print axioms Brief824.Bad.same_number
#print axioms Brief824.Bad.address
#print axioms Brief824.Bad.starts
#print axioms Brief824.Bad.at_bit
#print axioms Brief824.Bad.fixed_pin
#print axioms Brief824.Bad.linked
#print axioms Brief824.Bad.raised
#print axioms Brief824.Bad.compile
#print axioms Brief824.Bad.same_test
#print axioms Brief824.Bad.no_bad
#print axioms Brief824.Bad.diagonal
#print axioms Brief824.Bad.section_test
#print axioms Brief824.Layer.block_iff
#print axioms Brief824.Layer.read_set
#print axioms Brief824.Layer.build
#print axioms Brief824.Layer.every
#print axioms Brief824.Layer.edges
#print axioms Brief824.Layer.original
#print axioms Brief824.Layer.opposite
#print axioms Brief824.Layer.word
#print axioms Brief824.Layer.missing
#print axioms Brief824.Layer.req_set
#print axioms Brief824.Layer.lower
#print axioms Brief824.Layer.make
#print axioms Brief824.Layer.raise
#print axioms Brief824.Layer.sat_iff
#print axioms Brief824.Layer.lift_layers
#print axioms Brief824.Layer.rel_up
#print axioms Brief824.Layer.projection
#print axioms Brief824.Run.bounded
#print axioms Brief824.Run.shares
#print axioms Brief824.Run.local_iff
#print axioms Brief824.Run.F.exists_at
#print axioms Brief824.Run.F.fetch_ok
#print axioms Brief824.Run.F.inc_ok
#print axioms Brief824.Run.F.transition_ok
#print axioms Brief824.Run.F.steps_ok
#print axioms Brief824.Run.F.rows_ok
#print axioms Brief824.Run.F.init_ok
#print axioms Brief824.Run.F.halt_ok
#print axioms Brief824.Run.F.full_ok
#print axioms Brief824.Run.F.all_ok'
#print axioms Brief824.Run.open_table
#print axioms Brief824.Run.program_up
#print axioms Brief824.Run.back
#print axioms Brief824.Run.safe_iff
#print axioms Brief824.Run.stopped_iff
#print axioms Brief824.Run.pattern_up
#print axioms Brief824.Run.same_open
#print axioms Brief824.Run.literals
#print axioms Brief824.Run.wires
#print axioms Brief824.Run.same_wires
#print axioms Brief824.Run.applies
#print axioms Brief824.Run.covers
#print axioms Brief824.Run.solution
#print axioms Brief824.Run.cone_graph
#print axioms Brief824.Run.same_program
#print axioms Brief824.Run.hit_iff
#print axioms Brief824.Run.no_hit
#print axioms Brief824.Run.universal
#print axioms Brief824.Run.diagonal_cone
#print axioms Brief824.Run.section_cone
#print axioms Brief824.Run.negative_cone
#print axioms Brief824.Run.upward_diagonal
#print axioms Brief824.Swap.graph_in
#print axioms Brief824.Swap.graph_iff
#print axioms Brief824.Swap.total
#print axioms Brief824.Swap.sw_pair
#print axioms Brief824.Swap.sw_iff
#print axioms Brief824.Swap.twice
#print axioms Brief824.Swap.pull
#print axioms Brief824.Swap.transpose
#print axioms Brief824.Swap.first
#print axioms Brief824.Swap.second
#print axioms Brief824.Swap.fixed
#print axioms Brief824.Swap.correct
#print axioms Brief824.Swap.test
#print axioms Brief824.Swap.commutes
#print axioms Brief824.Swap.lift
#print axioms Brief824.Run.joint_in
#print axioms Brief824.Run.eventual_bound
#print axioms Brief824.Run.joint_cover
#print axioms Brief824.Run.joint_solution
#print axioms Brief824.Run.joint_projection
#print axioms Brief824.Run.descend_upper
#print axioms Brief824.restrict_ideal
#print axioms Brief824.ideal_transfer
#print axioms Brief824.Table.unique
#print axioms Brief824.Table.assign
#print axioms Brief824.Table.form_ok
#print axioms Brief824.Table.good
#print axioms Brief824.Table.enumeration
#print axioms Brief824.Table.rigid
#print axioms Brief824.Table.addr_ok
#print axioms Brief824.Table.name_ok
#print axioms Brief824.Table.attempt_ok
#print axioms Brief824.Table.requests
#print axioms Brief824.Principal.valid_extra
#print axioms Brief824.Principal.old_row
#print axioms Brief824.Principal.new_row
#print axioms Brief824.Principal.add_input
#print axioms Brief824.Principal.fst_in
#print axioms Brief824.Principal.snd_in
#print axioms Brief824.Principal.fst_eq
#print axioms Brief824.Principal.snd_eq
#print axioms Brief824.Principal.both_rel
#print axioms Brief824.Principal.couples
#print axioms Brief824.Principal.route
#print axioms Brief824.Principal.routing
#print axioms Brief824.Principal.matches_code
#print axioms Brief824.Principal.working
#print axioms Brief824.Principal.cylinder
#print axioms Brief824.Principal.matches_iff
#print axioms Brief824.Principal.depends
#print axioms Brief824.Principal.bit
#print axioms Brief824.Principal.program_test
#print axioms Brief824.Principal.per_program
#print axioms Brief824.principal_borel
#print axioms Brief824.ordinary_principal
