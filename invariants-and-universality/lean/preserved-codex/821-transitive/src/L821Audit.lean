import L821Final

open IU821Internal
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped ENNReal

-- Require both literal clauses and their complete common telescope.
#check (@IU821Internal.printed_local_selection_821 :
  ∀ M : ZFSet.{0}, ZFModel M → AD M →
    ∀ R : ZFSet.{0}, R ∈ M → Typed M R → Total M R →
      (∃ f : Cantor → Cantor, codedSelector M f ∧
        ∃ E : ℕ → Set Cantor, openSequence M E ∧
          (∀ n, fairHaar (E n) ≤ (2⁻¹ : ℝ≥0∞)^n) ∧
          ∀ x, realIn M x → x ∉ ⋂ n, E n → holds R x (f x)) ∧
      (∃ g : Cantor → Cantor, codedSelector M g ∧
        ∃ D : ℕ → Set Cantor, openSequence M D ∧
          (∀ n, Dense (D n)) ∧
          ∀ x, realIn M x → x ∈ ⋂ n, D n → holds R x (g x)))

set_option pp.universes true in
#check @IU821Internal.printed_local_selection_measure_821
#check @IU821Internal.printed_local_selection_category_821
#print IU821Internal.printed_local_selection_821
#print IU821Internal.LocalSelection
#print IU821Internal.Z
#print IU821Internal.ZFModel
#print IUActualGroundForcing.BaseFragment
#print IU821Internal.AD
#print IU821Internal.realIn
#print IU821Internal.playIn
#print IU821Internal.playCode
#print IU821Internal.strategyCode
#print IU821Internal.follows
#print IU821Internal.before
#print IU821Internal.Typed
#print IU821Internal.Total
#print IU821Internal.holds
#print IU821Internal.openSequence
#print IU821Internal.opensCode
#print IU821Internal.codedSelector
#print IU821Internal.selectorGraph
#print IU821Internal.bitWitness
#print IU821Internal.basicOpen
#print IU821Internal.DenseCode
#print IU821Internal.BudgetCode
#print IU821Internal.wordsAt
#print IU821Internal.Solovay
#print IU821Internal.catPay
#print IU821Internal.catX
#print IU821Internal.catY
#check IU821Internal.conull_certificate
#check IU821Internal.comeager_certificate
#check IU821Internal.output_iff
#check IU821Internal.solovay_formula
#check IU821Internal.category_determined
#check IU821Internal.AD.real_choice
#check IU821Internal.internal_generic
#check IU821Internal.internalBranch
#check IU821Internal.tree_resident
#check IU821Internal.finite_avoidance
#check IU821Internal.positive_piece
#check IU821Internal.best_pieces
#check IU821Internal.full_cover

-- Every named definition, structure, class, instance and theorem
-- introduced by the continuation is checked below for transitive axioms.
#print axioms IU821Internal.GameData
#print axioms IU821Internal.tag
#print axioms IU821Internal.space
#print axioms IU821Internal.tag_inj
#print axioms IU821Internal.space_mem
#print axioms IU821Internal.tag_in
#print axioms IU821Internal.tag_mem
#print axioms IU821Internal.instGameDataNat
#print axioms IU821Internal.instGameDataListNat
#print axioms IU821Internal.instGameDataListBool
#print axioms IU821Internal.IC
#print axioms IU821Internal.IP
#print axioms IU821Internal.instGameDataIC
#print axioms IU821Internal.instGameDataIP
#print axioms IU821Internal.instGameDataProd
#print axioms IU821Internal.pool
#print axioms IU821Internal.IPred
#print axioms IU821Internal.IFun
#print axioms IU821Internal.in_pool
#print axioms IU821Internal.in_rel
#print axioms IU821Internal.IPred.of_test
#print axioms IU821Internal.IPred.congr
#print axioms IU821Internal.IFun.congr
#print axioms IU821Internal.IPred.and
#print axioms IU821Internal.IPred.not
#print axioms IU821Internal.IPred.or
#print axioms IU821Internal.IPred.imp
#print axioms IU821Internal.IPred.iff
#print axioms IU821Internal.IPred.ex
#print axioms IU821Internal.IPred.all
#print axioms IU821Internal.IPred.binaryTest
#print axioms IU821Internal.IFun.test
#print axioms IU821Internal.IFun.id
#print axioms IU821Internal.IFun.const
#print axioms IU821Internal.IFun.fst
#print axioms IU821Internal.IFun.snd
#print axioms IU821Internal.table
#print axioms IU821Internal.IFun.mem
#print axioms IU821Internal.table_eq
#print axioms IU821Internal.IFun.comp
#print axioms IU821Internal.IPred.pull
#print axioms IU821Internal.IFun.zip
#print axioms IU821Internal.IFun.equal
#print axioms IU821Internal.IFun.up
#print axioms IU821Internal.IPred.up
#print axioms IU821Internal.IFun.cond
#print axioms IU821Internal.IFun.app1
#print axioms IU821Internal.IFun.app2
#print axioms IU821Internal.IFun.unique
#print axioms IU821Internal.IFun.least
#print axioms IU821Internal.IFun.memOf
#print axioms IU821Internal.IFun.inSet
#print axioms IU821Internal.IFun.atPlay
#print axioms IU821Internal.IFun.atReal
#print axioms IU821Internal.IFun.strat
#print axioms IU821Internal.IFun.relates
#print axioms IU821Internal.IFun.lt
#print axioms IU821Internal.IFun.le
#print axioms IU821Internal.arith_op
#print axioms IU821Internal.IFun.add
#print axioms IU821Internal.IFun.mul
#print axioms IU821Internal.IFun.npair
#print axioms IU821Internal.IFun.split
#print axioms IU821Internal.NextVia
#print axioms IU821Internal.next_via
#print axioms IU821Internal.IFun.iter
#print axioms IU821Internal.IFun.pow2
#print axioms IU821Internal.IFun.taggable
#print axioms IU821Internal.IFun.included
#print axioms IU821Internal.IFun.readsWord
#print axioms IU821Internal.list_domain
#print axioms IU821Internal.IFun.lengthVia
#print axioms IU821Internal.IFun.len
#print axioms IU821Internal.IFun.wlen
#print axioms IU821Internal.tailOf
#print axioms IU821Internal.tail_shift
#print axioms IU821Internal.readEntry
#print axioms IU821Internal.entry_at
#print axioms IU821Internal.readList_length
#print axioms IU821Internal.IFun.entry
#print axioms IU821Internal.nth_eq
#print axioms IU821Internal.IFun.beforeOf
#print axioms IU821Internal.IFun.asList
#print axioms IU821Internal.IPred.asDigit
#print axioms IU821Internal.IFun.asWord
#print axioms IU821Internal.IFun.inBan
#print axioms IU821Internal.IFun.hits
#print axioms IU821Internal.Marked
#print axioms IU821Internal.instGameDataMarked
#print axioms IU821Internal.IFun.mark
#print axioms IU821Internal.IPred.fix
#print axioms IU821Internal.IPred.fiber
#print axioms IU821Internal.IPred.collect
#print axioms IU821Internal.IPred.fin
#print axioms IU821Internal.Numbered
#print axioms IU821Internal.numbered_iff
#print axioms IU821Internal.IPred.numbered
#print axioms IU821Internal.IPred.count
#print axioms IU821Internal.IFun.maxOf
#print axioms IU821Internal.list_incl
#print axioms IU821Internal.word_incl
#print axioms IU821Internal.IFun.prefixOf
#print axioms IU821Internal.IFun.stageCount
#print axioms IU821Internal.IFun.banSize
#print axioms IU821Internal.IFun.banOK
#print axioms IU821Internal.IFun.legalMeasure
#print axioms IU821Internal.IFun.graph_in
#print axioms IU821Internal.IFun.play
#print axioms IU821Internal.IPred.tape
#print axioms IU821Internal.IFun.stream
#print axioms IU821Internal.IPred.stream
#print axioms IU821Internal.IFun.atStream
#print axioms IU821Internal.IPred.toBasis
#print axioms IU821Internal.IPred.toOpen
#print axioms IU821Internal.IFun.openSet
#print axioms IU821Internal.IFun.openConstant
#print axioms IU821Internal.IPred.det
#print axioms IU821Internal.bitsOf
#print axioms IU821Internal.bitsCode
#print axioms IU821Internal.bits_restore
#print axioms IU821Internal.evenX
#print axioms IU821Internal.evenY
#print axioms IU821Internal.oddB
#print axioms IU821Internal.Solovay
#print axioms IU821Internal.internal_even
#print axioms IU821Internal.internal_payoff
#print axioms IU821Internal.solovay_formula
#print axioms IU821Internal.solovay_determined
#print axioms IU821Internal.zeroGet
#print axioms IU821Internal.IFun.nth
#print axioms IU821Internal.IFun.snoc
#print axioms IU821Internal.IFun.half
#print axioms IU821Internal.IFun.parity
#print axioms IU821Internal.run_snoc
#print axioms IU821Internal.IFun.runHist
#print axioms IU821Internal.IFun.runDigit
#print axioms IU821Internal.run_internal
#print axioms IU821Internal.run_prefix
#print axioms IU821Internal.run_response
#print axioms IU821Internal.has_code
#print axioms IU821Internal.banName
#print axioms IU821Internal.read_name
#print axioms IU821Internal.IFun.canonical
#print axioms IU821Internal.withBans
#print axioms IU821Internal.firstGame
#print axioms IU821Internal.first_history
#print axioms IU821Internal.first_x
#print axioms IU821Internal.first_y
#print axioms IU821Internal.first_odd
#print axioms IU821Internal.eventually_internal
#print axioms IU821Internal.IWins
#print axioms IU821Internal.first_correct
#print axioms IU821Internal.finite_avoidance
#print axioms IU821Internal.positive_projection
#print axioms IU821Internal.pairsOf
#print axioms IU821Internal.IFun.pairStream
#print axioms IU821Internal.pairs_internal
#print axioms IU821Internal.withBits
#print axioms IU821Internal.second_xy
#print axioms IU821Internal.secondGame
#print axioms IU821Internal.second_history
#print axioms IU821Internal.IIWins
#print axioms IU821Internal.second_legal
#print axioms IU821Internal.danger
#print axioms IU821Internal.danger_internal
#print axioms IU821Internal.danger_bound
#print axioms IU821Internal.no_second
#print axioms IU821Internal.first_wins
#print axioms IU821Internal.pad
#print axioms IU821Internal.pad_ofFn
#print axioms IU821Internal.pad_mem
#print axioms IU821Internal.IFun.padding
#print axioms IU821Internal.descend
#print axioms IU821Internal.descend_tail
#print axioms IU821Internal.descend_node
#print axioms IU821Internal.IFun.lookup
#print axioms IU821Internal.IFun.answer
#print axioms IU821Internal.IFun.opponent
#print axioms IU821Internal.IFun.plotMove
#print axioms IU821Internal.IFun.plotX
#print axioms IU821Internal.IFun.plotY
#print axioms IU821Internal.IFun.verifies
#print axioms IU821Internal.IFun.widthOf
#print axioms IU821Internal.IFun.acceptance
#print axioms IU821Internal.tree_resident
#print axioms IU821Internal.positive_code
#print axioms IU821Internal.plot_valid
#print axioms IU821Internal.Piece
#print axioms IU821Internal.omitSet
#print axioms IU821Internal.onSet
#print axioms IU821Internal.yesSet
#print axioms IU821Internal.Works
#print axioms IU821Internal.IFun.omitted
#print axioms IU821Internal.IFun.yes
#print axioms IU821Internal.works_internal
#print axioms IU821Internal.failsAt
#print axioms IU821Internal.bitAtWord
#print axioms IU821Internal.plot_piece_codes
#print axioms IU821Internal.pad_agrees
#print axioms IU821Internal.fails_open
#print axioms IU821Internal.same_reads
#print axioms IU821Internal.yes_open
#print axioms IU821Internal.internal_piece
#print axioms IU821Internal.tiny
#print axioms IU821Internal.tiny_pos
#print axioms IU821Internal.tiny_sum
#print axioms IU821Internal.exponents
#print axioms IU821Internal.exponents_in
#print axioms IU821Internal.total_budget
#print axioms IU821Internal.positive_piece
#print axioms IU821Internal.omit_open
#print axioms IU821Internal.on_closed
#print axioms IU821Internal.internal_disjoint
#print axioms IU821Internal.reaches
#print axioms IU821Internal.capBasis
#print axioms IU821Internal.reaches_mono
#print axioms IU821Internal.reaches_at
#print axioms IU821Internal.cap_open
#print axioms IU821Internal.union_open
#print axioms IU821Internal.IFun.reaches
#print axioms IU821Internal.IPred.reaches
#print axioms IU821Internal.IPred.reach
#print axioms IU821Internal.mergeYes
#print axioms IU821Internal.merge_codes
#print axioms IU821Internal.merge_piece
#print axioms IU821Internal.internal_real_sequence
#print axioms IU821Internal.sideA
#print axioms IU821Internal.sideB
#print axioms IU821Internal.decode_all
#print axioms IU821Internal.decodePiece
#print axioms IU821Internal.decode_internal
#print axioms IU821Internal.encTest
#print axioms IU821Internal.enc_test
#print axioms IU821Internal.decode_surj
#print axioms IU821Internal.piece_sequence
#print axioms IU821Internal.basic_stages
#print axioms IU821Internal.mono_stages
#print axioms IU821Internal.cost
#print axioms IU821Internal.cost_iff
#print axioms IU821Internal.IFun.costTest
#print axioms IU821Internal.IFun.tinyTest
#print axioms IU821Internal.Near
#print axioms IU821Internal.near_internal
#print axioms IU821Internal.unit_cost
#print axioms IU821Internal.exists_near
#print axioms IU821Internal.near_bound
#print axioms IU821Internal.best_pieces
#print axioms IU821Internal.IPred.select
#print axioms IU821Internal.misses
#print axioms IU821Internal.misses_eq
#print axioms IU821Internal.IFun.missesCode
#print axioms IU821Internal.IFun.capCode
#print axioms IU821Internal.stage_loss
#print axioms IU821Internal.stage_loss_test
#print axioms IU821Internal.internal_stages
#print axioms IU821Internal.open_union_code
#print axioms IU821Internal.closed_residual
#print axioms IU821Internal.full_cover
#print axioms IU821Internal.finiteBasis
#print axioms IU821Internal.finite_open
#print axioms IU821Internal.finite_resident
#print axioms IU821Internal.small_cover
#print axioms IU821Internal.pieceOpens
#print axioms IU821Internal.coded_piece_opens
#print axioms IU821Internal.coded_omissions
#print axioms IU821Internal.printed_local_selection_measure_821
#print axioms IU821Internal.IFun.diff
#print axioms IU821Internal.IFun.listAppend
#print axioms IU821Internal.IFun.asDigits
#print axioms IU821Internal.IFun.wordAppend
#print axioms IU821Internal.block821
#print axioms IU821Internal.block_pos
#print axioms IU821Internal.block_enc
#print axioms IU821Internal.IFun.blockOf
#print axioms IU821Internal.track
#print axioms IU821Internal.track_append
#print axioms IU821Internal.track_singleton
#print axioms IU821Internal.track_len
#print axioms IU821Internal.track_mono
#print axioms IU821Internal.before_add
#print axioms IU821Internal.before_all
#print axioms IU821Internal.IFun.tracked
#print axioms IU821Internal.catX
#print axioms IU821Internal.catY
#print axioms IU821Internal.catPay
#print axioms IU821Internal.IFun.witnessBit
#print axioms IU821Internal.category_formula
#print axioms IU821Internal.category_determined
#print axioms IU821Internal.turnPair
#print axioms IU821Internal.IFun.turn
#print axioms IU821Internal.requirements
#print axioms IU821Internal.bank
#print axioms IU821Internal.bank_dense
#print axioms IU821Internal.bank_generic
#print axioms IU821Internal.guardBasis
#print axioms IU821Internal.guard_eq
#print axioms IU821Internal.coded_bank
#print axioms IU821Internal.IFun.firstNat
#print axioms IU821Internal.pickBlock
#print axioms IU821Internal.IFun.pick
#print axioms IU821Internal.pick_hits
#print axioms IU821Internal.greedyHist
#print axioms IU821Internal.greedyPlay
#print axioms IU821Internal.IFun.greedy
#print axioms IU821Internal.greedy_in
#print axioms IU821Internal.greedy_length
#print axioms IU821Internal.greedy_prefix
#print axioms IU821Internal.greedy_stable
#print axioms IU821Internal.greedy_initial
#print axioms IU821Internal.greedy_cylinder
#print axioms IU821Internal.greedy_realizes
#print axioms IU821Internal.two_moves
#print axioms IU821Internal.greedy_follows_I
#print axioms IU821Internal.witness_I
#print axioms IU821Internal.greedy_follows_II
#print axioms IU821Internal.blank821
#print axioms IU821Internal.blank_in
#print axioms IU821Internal.no_category_I
#print axioms IU821Internal.categoryAnswer
#print axioms IU821Internal.category_II
#print axioms IU821Internal.pick_local
#print axioms IU821Internal.history_local
#print axioms IU821Internal.bit_local
#print axioms IU821Internal.yesWords
#print axioms IU821Internal.answerBank
#print axioms IU821Internal.coded_answer
#print axioms IU821Internal.answer_eval
#print axioms IU821Internal.IFun.denseTest
#print axioms IU821Internal.IFun.budgetTest
#print axioms IU821Internal.openSequence.internal
#print axioms IU821Internal.intersection_internal
#print axioms IU821Internal.conull_certificate
#print axioms IU821Internal.comeager_certificate
#print axioms IU821Internal.printed_local_selection_category_821
#print axioms IU821Internal.printed_local_selection_821
