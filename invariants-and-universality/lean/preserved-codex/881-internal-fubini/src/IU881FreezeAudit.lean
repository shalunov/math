import IU881Obligation
open IU823FO IU881 IU881.Shift IU881.Freeze
universe u
#check (IU881.Printed : Model.{u} → Prop)
#check (IU881.Freeze.printed_obligation : ∀ M : Model.{u}, ¬ IU881.Printed M → AD M ∧ failureCode M)
#check (IU881.Freeze.exact_row_obligation :
  ∀ {M : Model.{u}}, AD M → (lostRow M ↔ failureCode M))
#check (IU881.Freeze.no_bad_sections : ∀ {M : Model.{u}}, AD M → ¬ BadSections M)
#check (IU881.Freeze.no_common_lower : ∀ {M : Model.{u}}, AD M → ¬ commonLower M)
#check (IU881.Freeze.no_new_constant : ∀ {M : Model.{u}}, AD M → ¬ newConstant M)
#check (IU881.Freeze.cone_avoidance :
  ∀ {M : Model.{u}} {p c : Real M}, AD M → ¬ TLe c p → Fair M (fun y => ¬ TLe c (join p y)))
#check IU881.Shift.shifted_law
#check IU881.Shift.remaining_tests
#print IU881.Printed
#print IU881.cancellation
#print IU881.rigidity
#print IU881.outer
#print IU881.coins
#print IU881.Fair
#print IU881.RK
#print IU881.Shift.lostRow
#print IU881.Freeze.failsSlice
#print IU881.Freeze.missedBase
#print IU881.Freeze.failureCode
#print IU881.Freeze.obstructs
#print IU881.Freeze.live
#print IU881.Freeze.imageAt
#print IU881.Freeze.consistent
#print IU881.Freeze.continuity
#check IU881.Freeze.selectBits
#print axioms IU881.Freeze.selectBits
#check IU881.Freeze.selectV
#print axioms IU881.Freeze.selectV
#check IU881.Freeze.select_bit
#print axioms IU881.Freeze.select_bit
#check IU881.Freeze.select_fair
#print axioms IU881.Freeze.select_fair
#check IU881.Freeze.frontTape
#print axioms IU881.Freeze.frontTape
#check IU881.Freeze.backTape
#print axioms IU881.Freeze.backTape
#check IU881.Freeze.ev_in
#print axioms IU881.Freeze.ev_in
#check IU881.Freeze.odd_in
#print axioms IU881.Freeze.odd_in
#check IU881.Freeze.front_join
#print axioms IU881.Freeze.front_join
#check IU881.Freeze.back_join
#print axioms IU881.Freeze.back_join
#check IU881.Freeze.join_tapes
#print axioms IU881.Freeze.join_tapes
#check IU881.Freeze.resample
#print axioms IU881.Freeze.resample
#check IU881.Freeze.resample_in
#print axioms IU881.Freeze.resample_in
#check IU881.Freeze.ev_inj
#print axioms IU881.Freeze.ev_inj
#check IU881.Freeze.odd_inj
#print axioms IU881.Freeze.odd_inj
#check IU881.Freeze.ev_ne_odd
#print axioms IU881.Freeze.ev_ne_odd
#check IU881.Freeze.resample_inj
#print axioms IU881.Freeze.resample_inj
#check IU881.Freeze.splice
#print axioms IU881.Freeze.splice
#check IU881.Freeze.spliceV
#print axioms IU881.Freeze.spliceV
#check IU881.Freeze.splice_row
#print axioms IU881.Freeze.splice_row
#check IU881.Freeze.splice_other
#print axioms IU881.Freeze.splice_other
#check IU881.Freeze.joint
#print axioms IU881.Freeze.joint
#check IU881.Freeze.splice_law
#print axioms IU881.Freeze.splice_law
#check IU881.Freeze.replaceRow
#print axioms IU881.Freeze.replaceRow
#check IU881.Freeze.replaceV
#print axioms IU881.Freeze.replaceV
#check IU881.Freeze.replace_mem
#print axioms IU881.Freeze.replace_mem
#check IU881.Freeze.replace_get
#print axioms IU881.Freeze.replace_get
#check IU881.Freeze.entry
#print axioms IU881.Freeze.entry
#check IU881.Freeze.vector_splice
#print axioms IU881.Freeze.vector_splice
#check IU881.Freeze.sectionMap
#print axioms IU881.Freeze.sectionMap
#check IU881.Freeze.section_mem
#print axioms IU881.Freeze.section_mem
#check IU881.Freeze.section_read
#print axioms IU881.Freeze.section_read
#check IU881.Freeze.value
#print axioms IU881.Freeze.value
#check IU881.Freeze.rowOutput
#print axioms IU881.Freeze.rowOutput
#check IU881.Freeze.section_splice
#print axioms IU881.Freeze.section_splice
#check IU881.Freeze.joint_row_law
#print axioms IU881.Freeze.joint_row_law
#check IU881.Freeze.rowOutputV
#print axioms IU881.Freeze.rowOutputV
#check IU881.Freeze.dataD
#print axioms IU881.Freeze.dataD
#check IU881.Freeze.misses
#print axioms IU881.Freeze.misses
#check IU881.Freeze.miss_mem
#print axioms IU881.Freeze.miss_mem
#check IU881.Freeze.shared_oracle
#print axioms IU881.Freeze.shared_oracle
#check IU881.Freeze.chosen
#print axioms IU881.Freeze.chosen
#check IU881.Freeze.chosenV
#print axioms IU881.Freeze.chosenV
#check IU881.Freeze.choose_reals
#print axioms IU881.Freeze.choose_reals
#check IU881.Freeze.word
#print axioms IU881.Freeze.word
#check IU881.Freeze.wordN
#print axioms IU881.Freeze.wordN
#check IU881.Freeze.word_unique
#print axioms IU881.Freeze.word_unique
#check IU881.Freeze.packOpen
#print axioms IU881.Freeze.packOpen
#check IU881.Freeze.pack_member
#print axioms IU881.Freeze.pack_member
#check IU881.Freeze.token
#print axioms IU881.Freeze.token
#check IU881.Freeze.unpack
#print axioms IU881.Freeze.unpack
#check IU881.Freeze.unpackV
#print axioms IU881.Freeze.unpackV
#check IU881.Freeze.coded_word
#print axioms IU881.Freeze.coded_word
#check IU881.Freeze.coded_hit
#print axioms IU881.Freeze.coded_hit
#check IU881.Freeze.coded_seen
#print axioms IU881.Freeze.coded_seen
#check IU881.Freeze.coded_budget
#print axioms IU881.Freeze.coded_budget
#check IU881.Freeze.window
#print axioms IU881.Freeze.window
#check IU881.Freeze.finiteWindow
#print axioms IU881.Freeze.finiteWindow
#check IU881.Freeze.totalWindow
#print axioms IU881.Freeze.totalWindow
#check IU881.Freeze.finiteV
#print axioms IU881.Freeze.finiteV
#check IU881.Freeze.finite_mem
#print axioms IU881.Freeze.finite_mem
#check IU881.Freeze.total_mem
#print axioms IU881.Freeze.total_mem
#check IU881.Freeze.seen_le
#print axioms IU881.Freeze.seen_le
#check IU881.Freeze.seen_sub
#print axioms IU881.Freeze.seen_sub
#check IU881.Freeze.budget_sub
#print axioms IU881.Freeze.budget_sub
#check IU881.Freeze.finite_step
#print axioms IU881.Freeze.finite_step
#check IU881.Freeze.allocated
#print axioms IU881.Freeze.allocated
#check IU881.Freeze.finite_budget
#print axioms IU881.Freeze.finite_budget
#check IU881.Freeze.all_budget
#print axioms IU881.Freeze.all_budget
#check IU881.Freeze.all_hit
#print axioms IU881.Freeze.all_hit
#check IU881.Freeze.qualifies
#print axioms IU881.Freeze.qualifies
#check IU881.Freeze.qualifiesD
#print axioms IU881.Freeze.qualifiesD
#check IU881.Freeze.fair_all
#print axioms IU881.Freeze.fair_all
#check IU881.Freeze.fair_every_row
#print axioms IU881.Freeze.fair_every_row
#check IU881.Freeze.words
#print axioms IU881.Freeze.words
#check IU881.Freeze.in_words
#print axioms IU881.Freeze.in_words
#check IU881.Freeze.cp_mono
#print axioms IU881.Freeze.cp_mono
#check IU881.Freeze.stack_bound
#print axioms IU881.Freeze.stack_bound
#check IU881.Freeze.word_ind
#print axioms IU881.Freeze.word_ind
#check IU881.Freeze.inj
#print axioms IU881.Freeze.inj
#check IU881.Freeze.fits
#print axioms IU881.Freeze.fits
#check IU881.Freeze.missesOne
#print axioms IU881.Freeze.missesOne
#check IU881.Freeze.injD
#print axioms IU881.Freeze.injD
#check IU881.Freeze.fitsD
#print axioms IU881.Freeze.fitsD
#check IU881.Freeze.inj_graph
#print axioms IU881.Freeze.inj_graph
#check IU881.Freeze.extend_graph
#print axioms IU881.Freeze.extend_graph
#check IU881.Freeze.compare
#print axioms IU881.Freeze.compare
#check IU881.Freeze.full
#print axioms IU881.Freeze.full
#check IU881.Freeze.twice_mono
#print axioms IU881.Freeze.twice_mono
#check IU881.Freeze.ev_add
#print axioms IU881.Freeze.ev_add
#check IU881.Freeze.parity_lt
#print axioms IU881.Freeze.parity_lt
#check IU881.Freeze.is_bit
#print axioms IU881.Freeze.is_bit
#check IU881.Freeze.weave
#print axioms IU881.Freeze.weave
#check IU881.Freeze.weaveV
#print axioms IU881.Freeze.weaveV
#check IU881.Freeze.weave_mem
#print axioms IU881.Freeze.weave_mem
#check IU881.Freeze.weave_sub
#print axioms IU881.Freeze.weave_sub
#check IU881.Freeze.weave_even
#print axioms IU881.Freeze.weave_even
#check IU881.Freeze.weave_odd
#print axioms IU881.Freeze.weave_odd
#check IU881.Freeze.weave_inj
#print axioms IU881.Freeze.weave_inj
#check IU881.Freeze.weave_agree
#print axioms IU881.Freeze.weave_agree
#check IU881.Freeze.weave_join
#print axioms IU881.Freeze.weave_join
#check IU881.Freeze.half
#print axioms IU881.Freeze.half
#check IU881.Freeze.halfV
#print axioms IU881.Freeze.halfV
#check IU881.Freeze.half_mem
#print axioms IU881.Freeze.half_mem
#check IU881.Freeze.half_sub
#print axioms IU881.Freeze.half_sub
#check IU881.Freeze.half_inj
#print axioms IU881.Freeze.half_inj
#check IU881.Freeze.vertical
#print axioms IU881.Freeze.vertical
#check IU881.Freeze.vertV
#print axioms IU881.Freeze.vertV
#check IU881.Freeze.vert_mem
#print axioms IU881.Freeze.vert_mem
#check IU881.Freeze.seen_carry
#print axioms IU881.Freeze.seen_carry
#check IU881.Freeze.vert_step
#print axioms IU881.Freeze.vert_step
#check IU881.Freeze.heavy
#print axioms IU881.Freeze.heavy
#check IU881.Freeze.heavyD
#print axioms IU881.Freeze.heavyD
#check IU881.Freeze.heavy_step
#print axioms IU881.Freeze.heavy_step
#check IU881.Freeze.heavy_mono
#print axioms IU881.Freeze.heavy_mono
#check IU881.Freeze.heavy_same
#print axioms IU881.Freeze.heavy_same
#check IU881.Freeze.bind
#print axioms IU881.Freeze.bind
#check IU881.Freeze.level
#print axioms IU881.Freeze.level
#check IU881.Freeze.level_mem
#print axioms IU881.Freeze.level_mem
#check IU881.Freeze.grid_bound
#print axioms IU881.Freeze.grid_bound
#check IU881.Freeze.excess
#print axioms IU881.Freeze.excess
#check IU881.Freeze.excess_mem
#print axioms IU881.Freeze.excess_mem
#check IU881.Freeze.excess_budget
#print axioms IU881.Freeze.excess_budget
#check IU881.Freeze.sliceOpen
#print axioms IU881.Freeze.sliceOpen
#check IU881.Freeze.sliceV
#print axioms IU881.Freeze.sliceV
#check IU881.Freeze.slice_mem
#print axioms IU881.Freeze.slice_mem
#check IU881.Freeze.slice_seen
#print axioms IU881.Freeze.slice_seen
#check IU881.Freeze.slice_budget
#print axioms IU881.Freeze.slice_budget
#check IU881.Freeze.slice_hit
#print axioms IU881.Freeze.slice_hit
#check IU881.Freeze.binaryD
#print axioms IU881.Freeze.binaryD
#check IU881.Freeze.affordable
#print axioms IU881.Freeze.affordable
#check IU881.Freeze.affordableD
#print axioms IU881.Freeze.affordableD
#check IU881.Freeze.weaker_budget
#print axioms IU881.Freeze.weaker_budget
#check IU881.Freeze.almost_budget
#print axioms IU881.Freeze.almost_budget
#check IU881.Freeze.sections
#print axioms IU881.Freeze.sections
#check IU881.Freeze.internal_sections
#print axioms IU881.Freeze.internal_sections
#check IU881.Freeze.swap_joint
#print axioms IU881.Freeze.swap_joint
#check IU881.Freeze.reverse_sections
#print axioms IU881.Freeze.reverse_sections
#check IU881.Freeze.avoids_level
#print axioms IU881.Freeze.avoids_level
#check IU881.Freeze.proper
#print axioms IU881.Freeze.proper
#check IU881.Freeze.realize
#print axioms IU881.Freeze.realize
#check IU881.Freeze.row_sections
#print axioms IU881.Freeze.row_sections
#check IU881.Freeze.rows_joint
#print axioms IU881.Freeze.rows_joint
#check IU881.Freeze.fixedProgram
#print axioms IU881.Freeze.fixedProgram
#check IU881.Freeze.avoid_computation
#print axioms IU881.Freeze.avoid_computation
#check IU881.Freeze.avoid_external
#print axioms IU881.Freeze.avoid_external
#check IU881.Freeze.common_program
#print axioms IU881.Freeze.common_program
#check IU881.Freeze.constant_program
#print axioms IU881.Freeze.constant_program
#check IU881.Freeze.decode
#print axioms IU881.Freeze.decode
#check IU881.Freeze.decodeV
#print axioms IU881.Freeze.decodeV
#check IU881.Freeze.decode_mem
#print axioms IU881.Freeze.decode_mem
#check IU881.Freeze.decode_sub
#print axioms IU881.Freeze.decode_sub
#check IU881.Freeze.decode_same
#print axioms IU881.Freeze.decode_same
#check IU881.Freeze.as_agree
#print axioms IU881.Freeze.as_agree
#check IU881.Freeze.decode_inj
#print axioms IU881.Freeze.decode_inj
#check IU881.Freeze.as_view
#print axioms IU881.Freeze.as_view
#check IU881.Freeze.numeric
#print axioms IU881.Freeze.numeric
#check IU881.Freeze.numeric_mem
#print axioms IU881.Freeze.numeric_mem
#check IU881.Freeze.from_open
#print axioms IU881.Freeze.from_open
#check IU881.Freeze.to_hit
#print axioms IU881.Freeze.to_hit
#check IU881.Freeze.numeric_bound
#print axioms IU881.Freeze.numeric_bound
#check IU881.Freeze.thin_to_fair
#print axioms IU881.Freeze.thin_to_fair
#check IU881.Freeze.bank
#print axioms IU881.Freeze.bank
#check IU881.Freeze.bank_row
#print axioms IU881.Freeze.bank_row
#check IU881.Freeze.valid
#print axioms IU881.Freeze.valid
#check IU881.Freeze.validD
#print axioms IU881.Freeze.validD
#check IU881.Freeze.valid_exists
#print axioms IU881.Freeze.valid_exists
#check IU881.Freeze.requested
#print axioms IU881.Freeze.requested
#check IU881.Freeze.requested_at
#print axioms IU881.Freeze.requested_at
#check IU881.Freeze.selector_pieces
#print axioms IU881.Freeze.selector_pieces
#check IU881.Freeze.appendBits
#print axioms IU881.Freeze.appendBits
#check IU881.Freeze.appendV
#print axioms IU881.Freeze.appendV
#check IU881.Freeze.app_mem
#print axioms IU881.Freeze.app_mem
#check IU881.Freeze.app_front
#print axioms IU881.Freeze.app_front
#check IU881.Freeze.app_back
#print axioms IU881.Freeze.app_back
#check IU881.Freeze.app_inj
#print axioms IU881.Freeze.app_inj
#check IU881.Freeze.unweave
#print axioms IU881.Freeze.unweave
#check IU881.Freeze.select_vertical
#print axioms IU881.Freeze.select_vertical
#check IU881.Freeze.upper_grid
#print axioms IU881.Freeze.upper_grid
#check IU881.Freeze.sub_length
#print axioms IU881.Freeze.sub_length
#check IU881.Freeze.price
#print axioms IU881.Freeze.price
#check IU881.Freeze.unpack_word
#print axioms IU881.Freeze.unpack_word
#check IU881.Freeze.signal
#print axioms IU881.Freeze.signal
#check IU881.Freeze.sameD
#print axioms IU881.Freeze.sameD
#check IU881.Freeze.signalD
#print axioms IU881.Freeze.signalD
#check IU881.Freeze.announced
#print axioms IU881.Freeze.announced
#check IU881.Freeze.announced_mem
#print axioms IU881.Freeze.announced_mem
#check IU881.Freeze.signal_hit
#print axioms IU881.Freeze.signal_hit
#check IU881.Freeze.piece_hit
#print axioms IU881.Freeze.piece_hit
#check IU881.Freeze.signal_shift
#print axioms IU881.Freeze.signal_shift
#check IU881.Freeze.signal_at
#print axioms IU881.Freeze.signal_at
#check IU881.Freeze.lives
#print axioms IU881.Freeze.lives
#check IU881.Freeze.liveD
#print axioms IU881.Freeze.liveD
#check IU881.Freeze.longest
#print axioms IU881.Freeze.longest
#check IU881.Freeze.signal_paid
#print axioms IU881.Freeze.signal_paid
#check IU881.Freeze.piece_budget
#print axioms IU881.Freeze.piece_budget
#check IU881.Freeze.one_piece
#print axioms IU881.Freeze.one_piece
#check IU881.Freeze.first_full
#print axioms IU881.Freeze.first_full
#check IU881.Freeze.every_to_joint
#print axioms IU881.Freeze.every_to_joint
#check IU881.Freeze.conditionalD
#print axioms IU881.Freeze.conditionalD
#check IU881.Freeze.fubini
#print axioms IU881.Freeze.fubini
#check IU881.Freeze.interchange
#print axioms IU881.Freeze.interchange
#check IU881.Freeze.coded_interchange
#print axioms IU881.Freeze.coded_interchange
#check IU881.Freeze.no_bad_sections
#print axioms IU881.Freeze.no_bad_sections
#check IU881.Freeze.freeze_exact
#print axioms IU881.Freeze.freeze_exact
#check IU881.Freeze.vertical_rigidity_conflict
#print axioms IU881.Freeze.vertical_rigidity_conflict
#check IU881.Freeze.two_tests
#print axioms IU881.Freeze.two_tests
#check IU881.Freeze.question
#print axioms IU881.Freeze.question
#check IU881.Freeze.question_at
#print axioms IU881.Freeze.question_at
#check IU881.Freeze.question_total
#print axioms IU881.Freeze.question_total
#check IU881.Freeze.compact_positive
#print axioms IU881.Freeze.compact_positive
#check IU881.Freeze.firstBits
#print axioms IU881.Freeze.firstBits
#check IU881.Freeze.firstBits_in
#print axioms IU881.Freeze.firstBits_in
#check IU881.Freeze.firstBits_inj
#print axioms IU881.Freeze.firstBits_inj
#check IU881.Freeze.prefix_agree
#print axioms IU881.Freeze.prefix_agree
#check IU881.Freeze.prefix_tail
#print axioms IU881.Freeze.prefix_tail
#check IU881.Freeze.small_pull
#print axioms IU881.Freeze.small_pull
#check IU881.Freeze.decide_tail
#print axioms IU881.Freeze.decide_tail
#check IU881.Freeze.tail_le
#print axioms IU881.Freeze.tail_le
#check IU881.Freeze.vector_tail
#print axioms IU881.Freeze.vector_tail
#check IU881.Freeze.outputD
#print axioms IU881.Freeze.outputD
#check IU881.Freeze.computesRow
#print axioms IU881.Freeze.computesRow
#check IU881.Freeze.uncomputed
#print axioms IU881.Freeze.uncomputed
#check IU881.Freeze.varies
#print axioms IU881.Freeze.varies
#check IU881.Freeze.noncapture
#print axioms IU881.Freeze.noncapture
#check IU881.Freeze.simultaneous_noncapture
#print axioms IU881.Freeze.simultaneous_noncapture
#check IU881.Freeze.failsSlice
#print axioms IU881.Freeze.failsSlice
#check IU881.Freeze.masked
#print axioms IU881.Freeze.masked
#check IU881.Freeze.single_position
#print axioms IU881.Freeze.single_position
#check IU881.Freeze.rigidity_single
#print axioms IU881.Freeze.rigidity_single
#check IU881.Freeze.by_rows
#print axioms IU881.Freeze.by_rows
#check IU881.Freeze.overwrite
#print axioms IU881.Freeze.overwrite
#check IU881.Freeze.resampling
#print axioms IU881.Freeze.resampling
#check IU881.Freeze.erase
#print axioms IU881.Freeze.erase
#check IU881.Freeze.eraseD
#print axioms IU881.Freeze.eraseD
#check IU881.Freeze.erase_row
#print axioms IU881.Freeze.erase_row
#check IU881.Freeze.block
#print axioms IU881.Freeze.block
#check IU881.Freeze.mix
#print axioms IU881.Freeze.mix
#check IU881.Freeze.block_in
#print axioms IU881.Freeze.block_in
#check IU881.Freeze.mixV
#print axioms IU881.Freeze.mixV
#check IU881.Freeze.row_mix
#print axioms IU881.Freeze.row_mix
#check IU881.Freeze.mix_succ
#print axioms IU881.Freeze.mix_succ
#check IU881.Freeze.retained
#print axioms IU881.Freeze.retained
#check IU881.Freeze.retainedD
#print axioms IU881.Freeze.retainedD
#check IU881.Freeze.unchanged
#print axioms IU881.Freeze.unchanged
#check IU881.Freeze.unchanged_zero
#print axioms IU881.Freeze.unchanged_zero
#check IU881.Freeze.unchanged_step
#print axioms IU881.Freeze.unchanged_step
#check IU881.Freeze.unchangedD
#print axioms IU881.Freeze.unchangedD
#check IU881.Freeze.unchanged_all
#print axioms IU881.Freeze.unchanged_all
#check IU881.Freeze.same_blocks
#print axioms IU881.Freeze.same_blocks
#check IU881.Freeze.independent_difference
#print axioms IU881.Freeze.independent_difference
#check IU881.Freeze.finite_contradiction
#print axioms IU881.Freeze.finite_contradiction
#check IU881.Freeze.escapes
#print axioms IU881.Freeze.escapes
#check IU881.Freeze.slice_or_escape
#print axioms IU881.Freeze.slice_or_escape
#check IU881.Freeze.representative
#print axioms IU881.Freeze.representative
#check IU881.Freeze.repV
#print axioms IU881.Freeze.repV
#check IU881.Freeze.rep_degree
#print axioms IU881.Freeze.rep_degree
#check IU881.Freeze.rep_complete
#print axioms IU881.Freeze.rep_complete
#check IU881.Freeze.named
#print axioms IU881.Freeze.named
#check IU881.Freeze.namedD
#print axioms IU881.Freeze.namedD
#check IU881.Freeze.names
#print axioms IU881.Freeze.names
#check IU881.Freeze.names_at
#print axioms IU881.Freeze.names_at
#check IU881.Freeze.names_total
#print axioms IU881.Freeze.names_total
#check IU881.Freeze.charts
#print axioms IU881.Freeze.charts
#check IU881.Freeze.chart_exists
#print axioms IU881.Freeze.chart_exists
#check IU881.Freeze.separated
#print axioms IU881.Freeze.separated
#check IU881.Freeze.separatedD
#print axioms IU881.Freeze.separatedD
#check IU881.Freeze.sep_diff
#print axioms IU881.Freeze.sep_diff
#check IU881.Freeze.sep_blocked
#print axioms IU881.Freeze.sep_blocked
#check IU881.Freeze.sep_local
#print axioms IU881.Freeze.sep_local
#check IU881.Freeze.estimate
#print axioms IU881.Freeze.estimate
#check IU881.Freeze.estimateD
#print axioms IU881.Freeze.estimateD
#check IU881.Freeze.estimate.mono
#print axioms IU881.Freeze.estimate.mono
#check IU881.Freeze.estimate.inter
#print axioms IU881.Freeze.estimate.inter
#check IU881.Freeze.estimate.all
#print axioms IU881.Freeze.estimate.all
#check IU881.Freeze.estimate_stage
#print axioms IU881.Freeze.estimate_stage
#check IU881.Freeze.patch
#print axioms IU881.Freeze.patch
#check IU881.Freeze.partialPatch
#print axioms IU881.Freeze.partialPatch
#check IU881.Freeze.preview
#print axioms IU881.Freeze.preview
#check IU881.Freeze.patch_in
#print axioms IU881.Freeze.patch_in
#check IU881.Freeze.partial_in
#print axioms IU881.Freeze.partial_in
#check IU881.Freeze.patch_inj
#print axioms IU881.Freeze.patch_inj
#check IU881.Freeze.previewV
#print axioms IU881.Freeze.previewV
#check IU881.Freeze.preview_local
#print axioms IU881.Freeze.preview_local
#check IU881.Freeze.equal_rows_tail
#print axioms IU881.Freeze.equal_rows_tail
#check IU881.Freeze.row_bit
#print axioms IU881.Freeze.row_bit
#check IU881.Freeze.preview_value
#print axioms IU881.Freeze.preview_value
#check IU881.Freeze.patch_value
#print axioms IU881.Freeze.patch_value
#check IU881.Freeze.safe
#print axioms IU881.Freeze.safe
#check IU881.Freeze.safeD
#print axioms IU881.Freeze.safeD
#check IU881.Freeze.safe_mono
#print axioms IU881.Freeze.safe_mono
#check IU881.Freeze.splitLaw
#print axioms IU881.Freeze.splitLaw
#check IU881.Freeze.preview_diff
#print axioms IU881.Freeze.preview_diff
#check IU881.Freeze.found_length
#print axioms IU881.Freeze.found_length
#check IU881.Freeze.attains
#print axioms IU881.Freeze.attains
#check IU881.Freeze.lengthAt
#print axioms IU881.Freeze.lengthAt
#check IU881.Freeze.attainsD
#print axioms IU881.Freeze.attainsD
#check IU881.Freeze.lengthStep
#print axioms IU881.Freeze.lengthStep
#check IU881.Freeze.length_fits
#print axioms IU881.Freeze.length_fits
#check IU881.Freeze.record
#print axioms IU881.Freeze.record
#check IU881.Freeze.recordD
#print axioms IU881.Freeze.recordD
#check IU881.Freeze.record_at
#print axioms IU881.Freeze.record_at
#check IU881.Freeze.threshold
#print axioms IU881.Freeze.threshold
#check IU881.Freeze.advance
#print axioms IU881.Freeze.advance
#check IU881.Freeze.advance_step
#print axioms IU881.Freeze.advance_step
#check IU881.Freeze.stateAt
#print axioms IU881.Freeze.stateAt
#check IU881.Freeze.times
#print axioms IU881.Freeze.times
#check IU881.Freeze.past
#print axioms IU881.Freeze.past
#check IU881.Freeze.stateN
#print axioms IU881.Freeze.stateN
#check IU881.Freeze.times_inside
#print axioms IU881.Freeze.times_inside
#check IU881.Freeze.times_eq
#print axioms IU881.Freeze.times_eq
#check IU881.Freeze.past_succ
#print axioms IU881.Freeze.past_succ
#check IU881.Freeze.past_at
#print axioms IU881.Freeze.past_at
#check IU881.Freeze.times_mono
#print axioms IU881.Freeze.times_mono
#check IU881.Freeze.times_initial
#print axioms IU881.Freeze.times_initial
#check IU881.Freeze.initial_agree
#print axioms IU881.Freeze.initial_agree
#check IU881.Freeze.preview_agree
#print axioms IU881.Freeze.preview_agree
#check IU881.Freeze.all_separated
#print axioms IU881.Freeze.all_separated
#check IU881.Freeze.limit_error
#print axioms IU881.Freeze.limit_error
#check IU881.Freeze.limit_collision
#print axioms IU881.Freeze.limit_collision
#check IU881.Freeze.no_escape
#print axioms IU881.Freeze.no_escape
#check IU881.Freeze.lost_to_slice
#print axioms IU881.Freeze.lost_to_slice
#check IU881.Freeze.slice_or_program
#print axioms IU881.Freeze.slice_or_program
#check IU881.Freeze.sample
#print axioms IU881.Freeze.sample
#check IU881.Freeze.tracks
#print axioms IU881.Freeze.tracks
#check IU881.Freeze.sampleN
#print axioms IU881.Freeze.sampleN
#check IU881.Freeze.oracleTest
#print axioms IU881.Freeze.oracleTest
#check IU881.Freeze.oracle_comp
#print axioms IU881.Freeze.oracle_comp
#check IU881.Freeze.oracle_tracks
#print axioms IU881.Freeze.oracle_tracks
#check IU881.Freeze.unary
#print axioms IU881.Freeze.unary
#check IU881.Freeze.unary_comp
#print axioms IU881.Freeze.unary_comp
#check IU881.Freeze.unary_tracks
#print axioms IU881.Freeze.unary_tracks
#check IU881.Freeze.applyTest
#print axioms IU881.Freeze.applyTest
#check IU881.Freeze.apply_comp
#print axioms IU881.Freeze.apply_comp
#check IU881.Freeze.apply_tracks
#print axioms IU881.Freeze.apply_tracks
#check IU881.Freeze.couple
#print axioms IU881.Freeze.couple
#check IU881.Freeze.couple_comp
#print axioms IU881.Freeze.couple_comp
#check IU881.Freeze.couple_tracks
#print axioms IU881.Freeze.couple_tracks
#check IU881.Freeze.iterSeq
#print axioms IU881.Freeze.iterSeq
#check IU881.Freeze.iterTest
#print axioms IU881.Freeze.iterTest
#check IU881.Freeze.seq_step
#print axioms IU881.Freeze.seq_step
#check IU881.Freeze.iter_comp
#print axioms IU881.Freeze.iter_comp
#check IU881.Freeze.step_inside
#print axioms IU881.Freeze.step_inside
#check IU881.Freeze.certify
#print axioms IU881.Freeze.certify
#check IU881.Freeze.certifyD
#print axioms IU881.Freeze.certifyD
#check IU881.Freeze.recursion_tracks
#print axioms IU881.Freeze.recursion_tracks
#check IU881.Freeze.tick
#print axioms IU881.Freeze.tick
#check IU881.Freeze.sweep
#print axioms IU881.Freeze.sweep
#check IU881.Freeze.searchTest
#print axioms IU881.Freeze.searchTest
#check IU881.Freeze.search_comp
#print axioms IU881.Freeze.search_comp
#check IU881.Freeze.sweep_step
#print axioms IU881.Freeze.sweep_step
#check IU881.Freeze.collected
#print axioms IU881.Freeze.collected
#check IU881.Freeze.searching
#print axioms IU881.Freeze.searching
#check IU881.Freeze.tick_exact
#print axioms IU881.Freeze.tick_exact
#check IU881.Freeze.search_state
#print axioms IU881.Freeze.search_state
#check IU881.Freeze.search_tracks
#print axioms IU881.Freeze.search_tracks
#check IU881.Freeze.pair_code
#print axioms IU881.Freeze.pair_code
#check IU881.Freeze.succ_code
#print axioms IU881.Freeze.succ_code
#check IU881.Freeze.op0
#print axioms IU881.Freeze.op0
#check IU881.Freeze.op1
#print axioms IU881.Freeze.op1
#check IU881.Freeze.op2
#print axioms IU881.Freeze.op2
#check IU881.Freeze.op3
#print axioms IU881.Freeze.op3
#check IU881.Freeze.op4
#print axioms IU881.Freeze.op4
#check IU881.Freeze.op5
#print axioms IU881.Freeze.op5
#check IU881.Freeze.op6
#print axioms IU881.Freeze.op6
#check IU881.Freeze.op7
#print axioms IU881.Freeze.op7
#check IU881.Freeze.op8
#print axioms IU881.Freeze.op8
#check IU881.Freeze.op9
#print axioms IU881.Freeze.op9
#check IU881.Freeze.op10
#print axioms IU881.Freeze.op10
#check IU881.Freeze.executed
#print axioms IU881.Freeze.executed
#check IU881.Freeze.readerAt
#print axioms IU881.Freeze.readerAt
#check IU881.Freeze.reader_exists
#print axioms IU881.Freeze.reader_exists
#check IU881.Freeze.execD
#print axioms IU881.Freeze.execD
#check IU881.Freeze.tracksD
#print axioms IU881.Freeze.tracksD
#check IU881.Freeze.readerD
#print axioms IU881.Freeze.readerD
#check IU881.Freeze.branchValue
#print axioms IU881.Freeze.branchValue
#check IU881.Freeze.reader_step
#print axioms IU881.Freeze.reader_step
#check IU881.Freeze.compile_row
#print axioms IU881.Freeze.compile_row
#check IU881.Freeze.reader_code
#print axioms IU881.Freeze.reader_code
#check IU881.Freeze.soundPiece
#print axioms IU881.Freeze.soundPiece
#check IU881.Freeze.program_piece
#print axioms IU881.Freeze.program_piece
#check IU881.Freeze.finite_cover
#print axioms IU881.Freeze.finite_cover
#check IU881.Freeze.voted
#print axioms IU881.Freeze.voted
#check IU881.Freeze.votedR
#print axioms IU881.Freeze.votedR
#check IU881.Freeze.votedL
#print axioms IU881.Freeze.votedL
#check IU881.Freeze.complete_at
#print axioms IU881.Freeze.complete_at
#check IU881.Freeze.ballot
#print axioms IU881.Freeze.ballot
#check IU881.Freeze.ballotR
#print axioms IU881.Freeze.ballotR
#check IU881.Freeze.ballotL
#print axioms IU881.Freeze.ballotL
#check IU881.Freeze.resultFits
#print axioms IU881.Freeze.resultFits
#check IU881.Freeze.true_vote
#print axioms IU881.Freeze.true_vote
#check IU881.Freeze.correct_vote
#print axioms IU881.Freeze.correct_vote
#check IU881.Freeze.majority_bank
#print axioms IU881.Freeze.majority_bank
#check IU881.Freeze.rebuild
#print axioms IU881.Freeze.rebuild
#check IU881.Freeze.rebuild_eq
#print axioms IU881.Freeze.rebuild_eq
#check IU881.Freeze.rebuild_cyl
#print axioms IU881.Freeze.rebuild_cyl
#check IU881.Freeze.is_level
#print axioms IU881.Freeze.is_level
#check IU881.Freeze.refused
#print axioms IU881.Freeze.refused
#check IU881.Freeze.refused_iff
#print axioms IU881.Freeze.refused_iff
#check IU881.Freeze.rawSlot
#print axioms IU881.Freeze.rawSlot
#check IU881.Freeze.cap
#print axioms IU881.Freeze.cap
#check IU881.Freeze.slot_eq
#print axioms IU881.Freeze.slot_eq
#check IU881.Freeze.cap_slot
#print axioms IU881.Freeze.cap_slot
#check IU881.Freeze.checks
#print axioms IU881.Freeze.checks
#check IU881.Freeze.checks_iff
#print axioms IU881.Freeze.checks_iff
#check IU881.Freeze.tests
#print axioms IU881.Freeze.tests
#check IU881.Freeze.tests.lt
#print axioms IU881.Freeze.tests.lt
#check IU881.Freeze.tests.neg
#print axioms IU881.Freeze.tests.neg
#check IU881.Freeze.tests.imp
#print axioms IU881.Freeze.tests.imp
#check IU881.Freeze.tests.and
#print axioms IU881.Freeze.tests.and
#check IU881.Freeze.tests.eq
#print axioms IU881.Freeze.tests.eq
#check IU881.Freeze.verifyStep
#print axioms IU881.Freeze.verifyStep
#check IU881.Freeze.verify_step
#print axioms IU881.Freeze.verify_step
#check IU881.Freeze.verify_iff
#print axioms IU881.Freeze.verify_iff
#check IU881.Freeze.tests.bounded
#print axioms IU881.Freeze.tests.bounded
#check IU881.Freeze.rebuild_comp
#print axioms IU881.Freeze.rebuild_comp
#check IU881.Freeze.cap_comp
#print axioms IU881.Freeze.cap_comp
#check IU881.Freeze.mask_comp
#print axioms IU881.Freeze.mask_comp
#check IU881.Freeze.refused_comp
#print axioms IU881.Freeze.refused_comp
#check IU881.Freeze.slot_comp
#print axioms IU881.Freeze.slot_comp
#check IU881.Freeze.checks_comp
#print axioms IU881.Freeze.checks_comp
#check IU881.Freeze.proposal
#print axioms IU881.Freeze.proposal
#check IU881.Freeze.proposal_test
#print axioms IU881.Freeze.proposal_test
#check IU881.Freeze.read_search
#print axioms IU881.Freeze.read_search
#check IU881.Freeze.recover_piece
#print axioms IU881.Freeze.recover_piece
#check IU881.Freeze.no_program
#print axioms IU881.Freeze.no_program
#check IU881.Freeze.cone_avoidance
#print axioms IU881.Freeze.cone_avoidance
#check IU881.Freeze.no_new_constant
#print axioms IU881.Freeze.no_new_constant
#check IU881.Freeze.no_common_lower
#print axioms IU881.Freeze.no_common_lower
#check IU881.Freeze.matching_conflict
#print axioms IU881.Freeze.matching_conflict
#check IU881.Freeze.slice_required
#print axioms IU881.Freeze.slice_required
#check IU881.Freeze.obs
#print axioms IU881.Freeze.obs
#check IU881.Freeze.obsV
#print axioms IU881.Freeze.obsV
#check IU881.Freeze.obs_tail
#print axioms IU881.Freeze.obs_tail
#check IU881.Freeze.obs_assoc
#print axioms IU881.Freeze.obs_assoc
#check IU881.Freeze.obs_symm
#print axioms IU881.Freeze.obs_symm
#check IU881.Freeze.diffuse
#print axioms IU881.Freeze.diffuse
#check IU881.Freeze.diffuseD
#print axioms IU881.Freeze.diffuseD
#check IU881.Freeze.typical
#print axioms IU881.Freeze.typical
#check IU881.Freeze.typicalD
#print axioms IU881.Freeze.typicalD
#check IU881.Freeze.diffuse_sections
#print axioms IU881.Freeze.diffuse_sections
#check IU881.Freeze.forgets
#print axioms IU881.Freeze.forgets
#check IU881.Freeze.diffuse_avoids
#print axioms IU881.Freeze.diffuse_avoids
#check IU881.Freeze.retains_or_forgets
#print axioms IU881.Freeze.retains_or_forgets
#check IU881.Freeze.both_halves
#print axioms IU881.Freeze.both_halves
#check IU881.Freeze.missedBase
#print axioms IU881.Freeze.missedBase
#check IU881.Freeze.missed_base
#print axioms IU881.Freeze.missed_base
#check IU881.Freeze.slice_equiv
#print axioms IU881.Freeze.slice_equiv
#check IU881.Freeze.label
#print axioms IU881.Freeze.label
#check IU881.Freeze.labelD
#print axioms IU881.Freeze.labelD
#check IU881.Freeze.labelGraph
#print axioms IU881.Freeze.labelGraph
#check IU881.Freeze.label_iff
#print axioms IU881.Freeze.label_iff
#check IU881.Freeze.label_total
#print axioms IU881.Freeze.label_total
#check IU881.Freeze.live
#print axioms IU881.Freeze.live
#check IU881.Freeze.showsName
#print axioms IU881.Freeze.showsName
#check IU881.Freeze.labeled_pieces
#print axioms IU881.Freeze.labeled_pieces
#check IU881.Freeze.labelSet
#print axioms IU881.Freeze.labelSet
#check IU881.Freeze.label_mem
#print axioms IU881.Freeze.label_mem
#check IU881.Freeze.picture
#print axioms IU881.Freeze.picture
#check IU881.Freeze.pictureV
#print axioms IU881.Freeze.pictureV
#check IU881.Freeze.picture_eq
#print axioms IU881.Freeze.picture_eq
#check IU881.Freeze.imageAt
#print axioms IU881.Freeze.imageAt
#check IU881.Freeze.imageV
#print axioms IU881.Freeze.imageV
#check IU881.Freeze.liveD'
#print axioms IU881.Freeze.liveD'
#check IU881.Freeze.presents
#print axioms IU881.Freeze.presents
#check IU881.Freeze.presentation
#print axioms IU881.Freeze.presentation
#check IU881.Freeze.escapes_lower
#print axioms IU881.Freeze.escapes_lower
#check IU881.Freeze.stableBit
#print axioms IU881.Freeze.stableBit
#check IU881.Freeze.stableBitD
#print axioms IU881.Freeze.stableBitD
#check IU881.Freeze.outside_open
#print axioms IU881.Freeze.outside_open
#check IU881.Freeze.bit_length
#print axioms IU881.Freeze.bit_length
#check IU881.Freeze.continuity
#print axioms IU881.Freeze.continuity
#check IU881.Freeze.modD
#print axioms IU881.Freeze.modD
#check IU881.Freeze.modulus
#print axioms IU881.Freeze.modulus
#check IU881.Freeze.consistent
#print axioms IU881.Freeze.consistent
#check IU881.Freeze.obstructs
#print axioms IU881.Freeze.obstructs
#check IU881.Freeze.failureCode
#print axioms IU881.Freeze.failureCode
#check IU881.Freeze.code_from_base
#print axioms IU881.Freeze.code_from_base
#check IU881.Freeze.recorded
#print axioms IU881.Freeze.recorded
#check IU881.Freeze.extendMap
#print axioms IU881.Freeze.extendMap
#check IU881.Freeze.extendV
#print axioms IU881.Freeze.extendV
#check IU881.Freeze.extend_mem
#print axioms IU881.Freeze.extend_mem
#check IU881.Freeze.base_from_code
#print axioms IU881.Freeze.base_from_code
#check IU881.Freeze.code_equiv
#print axioms IU881.Freeze.code_equiv
#check IU881.Freeze.loss_from_single
#print axioms IU881.Freeze.loss_from_single
#check IU881.Freeze.exact_row_obligation
#print axioms IU881.Freeze.exact_row_obligation
#check IU881.Freeze.printed_obligation
#print axioms IU881.Freeze.printed_obligation
