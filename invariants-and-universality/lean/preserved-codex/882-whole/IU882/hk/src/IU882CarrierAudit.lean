import IU882ConullBridge
open IU823FO IU882
universe u
#check (IU882.Statement.{u} : Prop)
#print IU882.Common
#print IU882.Strict
#print IU882.CJMST
#print IU882.RandomQ
#print IU882.Fair.Undecided
#print IU882.Fair.Conflict
#print IU882.Fair.rows
#check (IU882.Direct.direct_embedding : ∀ M : IU823FO.Model.{u}, IU882.Embedding M)
#check (IU882.Ray.cjmst : ∀ {M : IU823FO.Model.{u}}, AD M → IU882.CJMST M)
#check (IU882.Baire.category_fubini : ∀ {M : IU823FO.Model.{u}}, AD M → IU882.CategoryFubini M)
#check (IU882.strict_martin_category : ∀ {M : IU823FO.Model.{u}}, AD M →
  ∃ U, Ultra M (Deg M) U ∧ (∃ L, Martin M L ∧ Strict M (Deg M) U (Deg M) L) ∧
    ∀ a : Real M, ∃ W, Cat a W ∧ Strict M (Deg M) U (Deg M) W)
#check (IU882.Fair.boundary : ∀ {M : IU823FO.Model.{u}}, AD M →
  Common M ∨ IU882.Fair.Undecided M ∨ IU882.Fair.Conflict M)
#check IU882.Direct.dAgree
#print axioms IU882.Direct.dAgree
#check IU882.Direct.Agree.short
#print axioms IU882.Direct.Agree.short
#check IU882.Direct.Use.map
#print axioms IU882.Direct.Use.map
#check IU882.Direct.Use.both
#print axioms IU882.Direct.Use.both
#check IU882.Direct.smallUse
#print axioms IU882.Direct.smallUse
#check IU882.Direct.tick
#print axioms IU882.Direct.tick
#check IU882.Direct.loopUse
#print axioms IU882.Direct.loopUse
#check IU882.Direct.opUse
#print axioms IU882.Direct.opUse
#check IU882.Direct.finite_use
#print axioms IU882.Direct.finite_use
#check IU882.Direct.dComputesAt
#print axioms IU882.Direct.dComputesAt
#check IU882.Direct.continuous_cover
#print axioms IU882.Direct.continuous_cover
#check IU882.Direct.cp_mono
#print axioms IU882.Direct.cp_mono
#check IU882.Direct.bitSmall
#print axioms IU882.Direct.bitSmall
#check IU882.Direct.tabBound
#print axioms IU882.Direct.tabBound
#check IU882.Direct.dSlice
#print axioms IU882.Direct.dSlice
#check IU882.Direct.dProgress
#print axioms IU882.Direct.dProgress
#check IU882.Direct.progress0
#print axioms IU882.Direct.progress0
#check IU882.Direct.prefix_eq
#print axioms IU882.Direct.prefix_eq
#check IU882.Direct.progress_step
#print axioms IU882.Direct.progress_step
#check IU882.Direct.progress
#print axioms IU882.Direct.progress
#check IU882.Direct.good_exists
#print axioms IU882.Direct.good_exists
#check IU882.Direct.dGood
#print axioms IU882.Direct.dGood
#check IU882.Direct.block_ok
#print axioms IU882.Direct.block_ok
#check IU882.Direct.dBlock
#print axioms IU882.Direct.dBlock
#check IU882.Direct.more_step
#print axioms IU882.Direct.more_step
#check IU882.Direct.pos_zero
#print axioms IU882.Direct.pos_zero
#check IU882.Direct.pos_next
#print axioms IU882.Direct.pos_next
#check IU882.Direct.dPos
#print axioms IU882.Direct.dPos
#check IU882.Direct.dSlot
#print axioms IU882.Direct.dSlot
#check IU882.Direct.pos_lt
#print axioms IU882.Direct.pos_lt
#check IU882.Direct.pos_bound
#print axioms IU882.Direct.pos_bound
#check IU882.Direct.pos_mono
#print axioms IU882.Direct.pos_mono
#check IU882.Direct.slot_ok
#print axioms IU882.Direct.slot_ok
#check IU882.Direct.slot_low
#print axioms IU882.Direct.slot_low
#check IU882.Direct.slot_at
#print axioms IU882.Direct.slot_at
#check IU882.Direct.dDigit
#print axioms IU882.Direct.dDigit
#check IU882.Direct.dEncode
#print axioms IU882.Direct.dEncode
#check IU882.Direct.encode_bit
#print axioms IU882.Direct.encode_bit
#check IU882.Direct.slice_select
#print axioms IU882.Direct.slice_select
#check IU882.Direct.one_bit
#print axioms IU882.Direct.one_bit
#check IU882.Direct.preserves
#print axioms IU882.Direct.preserves
#check IU882.Direct.directs
#print axioms IU882.Direct.directs
#check IU882.Direct.reflects
#print axioms IU882.Direct.reflects
#check IU882.Direct.code_graph
#print axioms IU882.Direct.code_graph
#check IU882.Direct.local_graph
#print axioms IU882.Direct.local_graph
#check IU882.Direct.direct_embedding
#print axioms IU882.Direct.direct_embedding
#check IU882.Direct.coded_carrier
#print axioms IU882.Direct.coded_carrier
#check IU882.Ray.opp_ne
#print axioms IU882.Ray.opp_ne
#check IU882.Ray.rotA
#print axioms IU882.Ray.rotA
#check IU882.Ray.rotB
#print axioms IU882.Ray.rotB
#check IU882.Ray.rotC
#print axioms IU882.Ray.rotC
#check IU882.Ray.rot3
#print axioms IU882.Ray.rot3
#check IU882.Ray.turn_inj
#print axioms IU882.Ray.turn_inj
#check IU882.Ray.ceq
#print axioms IU882.Ray.ceq
#check IU882.Ray.cOpp
#print axioms IU882.Ray.cOpp
#check IU882.Ray.cTurn
#print axioms IU882.Ray.cTurn
#check IU882.Ray.dTurn
#print axioms IU882.Ray.dTurn
#check IU882.Ray.dParent
#print axioms IU882.Ray.dParent
#check IU882.Ray.dAdjust
#print axioms IU882.Ray.dAdjust
#check IU882.Ray.stripStep
#print axioms IU882.Ray.stripStep
#check IU882.Ray.dAdvance
#print axioms IU882.Ray.dAdvance
#check IU882.Ray.dRel
#print axioms IU882.Ray.dRel
#check IU882.Ray.adv0
#print axioms IU882.Ray.adv0
#check IU882.Ray.advS
#print axioms IU882.Ray.advS
#check IU882.Ray.fixedAdvance
#print axioms IU882.Ray.fixedAdvance
#check IU882.Ray.parent_lt
#print axioms IU882.Ray.parent_lt
#check IU882.Ray.stable
#print axioms IU882.Ray.stable
#check IU882.Ray.shift_rel
#print axioms IU882.Ray.shift_rel
#check IU882.Ray.rel_view
#print axioms IU882.Ray.rel_view
#check IU882.Ray.adjust_unique
#print axioms IU882.Ray.adjust_unique
#check IU882.Ray.inverse_unique
#print axioms IU882.Ray.inverse_unique
#check IU882.Ray.recovery
#print axioms IU882.Ray.recovery
#check IU882.Ray.cParent
#print axioms IU882.Ray.cParent
#check IU882.Ray.cAdjust
#print axioms IU882.Ray.cAdjust
#check IU882.Ray.cRel
#print axioms IU882.Ray.cRel
#check IU882.Ray.cRecover
#print axioms IU882.Ray.cRecover
#check IU882.Ray.cEdges
#print axioms IU882.Ray.cEdges
#check IU882.Ray.reads_path
#print axioms IU882.Ray.reads_path
#check IU882.Ray.cap
#print axioms IU882.Ray.cap
#check IU882.Ray.code_tail
#print axioms IU882.Ray.code_tail
#check IU882.Ray.dPaint
#print axioms IU882.Ray.dPaint
#check IU882.Ray.size_paint
#print axioms IU882.Ray.size_paint
#check IU882.Ray.increase
#print axioms IU882.Ray.increase
#check IU882.Ray.painted
#print axioms IU882.Ray.painted
#check IU882.Ray.before
#print axioms IU882.Ray.before
#check IU882.Ray.rStep
#print axioms IU882.Ray.rStep
#check IU882.Ray.dRounds
#print axioms IU882.Ray.dRounds
#check IU882.Ray.dPath
#print axioms IU882.Ray.dPath
#check IU882.Ray.dResult
#print axioms IU882.Ray.dResult
#check IU882.Ray.rd0
#print axioms IU882.Ray.rd0
#check IU882.Ray.rdS
#print axioms IU882.Ray.rdS
#check IU882.Ray.rdChain
#print axioms IU882.Ray.rdChain
#check IU882.Ray.pathIn
#print axioms IU882.Ray.pathIn
#check IU882.Ray.dUpdate
#print axioms IU882.Ray.dUpdate
#check IU882.Ray.replay
#print axioms IU882.Ray.replay
#check IU882.Ray.two0
#print axioms IU882.Ray.two0
#check IU882.Ray.two1
#print axioms IU882.Ray.two1
#check IU882.Ray.dLens
#print axioms IU882.Ray.dLens
#check IU882.Ray.showHue
#print axioms IU882.Ray.showHue
#check IU882.Ray.owned
#print axioms IU882.Ray.owned
#check IU882.Ray.foreign
#print axioms IU882.Ray.foreign
#check IU882.Ray.spin
#print axioms IU882.Ray.spin
#check IU882.Ray.equalEdges
#print axioms IU882.Ray.equalEdges
#check IU882.Ray.dCatch
#print axioms IU882.Ray.dCatch
#check IU882.Ray.dMatch
#print axioms IU882.Ray.dMatch
#check IU882.Ray.passive
#print axioms IU882.Ray.passive
#check IU882.Ray.active
#print axioms IU882.Ray.active
#check IU882.Ray.together
#print axioms IU882.Ray.together
#check IU882.Ray.tickStep
#print axioms IU882.Ray.tickStep
#check IU882.Ray.inShift
#print axioms IU882.Ray.inShift
#check IU882.Ray.inActions
#print axioms IU882.Ray.inActions
#check IU882.Ray.schedule
#print axioms IU882.Ray.schedule
#check IU882.Ray.initMatch
#print axioms IU882.Ray.initMatch
#check IU882.Ray.runs_match
#print axioms IU882.Ray.runs_match
#check IU882.Ray.samePosition
#print axioms IU882.Ray.samePosition
#check IU882.Ray.sync
#print axioms IU882.Ray.sync
#check IU882.Ray.game
#print axioms IU882.Ray.game
#check IU882.Ray.can_def
#print axioms IU882.Ray.can_def
#check IU882.Ray.determined
#print axioms IU882.Ray.determined
#check IU882.Ray.complementary
#print axioms IU882.Ray.complementary
#check IU882.Ray.three
#print axioms IU882.Ray.three
#check IU882.Ray.law
#print axioms IU882.Ray.law
#check IU882.Ray.respond
#print axioms IU882.Ray.respond
#check IU882.Ray.sendIn
#print axioms IU882.Ray.sendIn
#check IU882.Ray.sent
#print axioms IU882.Ray.sent
#check IU882.Ray.faithful
#print axioms IU882.Ray.faithful
#check IU882.Ray.delivered
#print axioms IU882.Ray.delivered
#check IU882.Ray.payload
#print axioms IU882.Ray.payload
#check IU882.Ray.cofinal
#print axioms IU882.Ray.cofinal
#check IU882.Ray.identical
#print axioms IU882.Ray.identical
#check IU882.Ray.lifted_projection
#print axioms IU882.Ray.lifted_projection
#check IU882.Ray.above_martin
#print axioms IU882.Ray.above_martin
#check IU882.Ray.cjmst
#print axioms IU882.Ray.cjmst
#check IU882.Baire.dAgree
#print axioms IU882.Baire.dAgree
#check IU882.Baire.agree.symm
#print axioms IU882.Baire.agree.symm
#check IU882.Baire.agree.mono
#print axioms IU882.Baire.agree.mono
#check IU882.Baire.agree.trans
#print axioms IU882.Baire.agree.trans
#check IU882.Baire.own
#print axioms IU882.Baire.own
#check IU882.Baire.cyl_ext
#print axioms IU882.Baire.cyl_ext
#check IU882.Baire.cyl_agree
#print axioms IU882.Baire.cyl_agree
#check IU882.Baire.basis
#print axioms IU882.Baire.basis
#check IU882.Baire.dHitsOpen
#print axioms IU882.Baire.dHitsOpen
#check IU882.Baire.openHits
#print axioms IU882.Baire.openHits
#check IU882.Baire.cover
#print axioms IU882.Baire.cover
#check IU882.Baire.large_mono
#print axioms IU882.Baire.large_mono
#check IU882.Baire.large_and
#print axioms IU882.Baire.large_and
#check IU882.Baire.seekStep
#print axioms IU882.Baire.seekStep
#check IU882.Baire.seek_spec
#print axioms IU882.Baire.seek_spec
#check IU882.Baire.openDef
#print axioms IU882.Baire.openDef
#check IU882.Baire.canForce
#print axioms IU882.Baire.canForce
#check IU882.Baire.insideIter
#print axioms IU882.Baire.insideIter
#check IU882.Baire.baire
#print axioms IU882.Baire.baire
#check IU882.Baire.display_bit
#print axioms IU882.Baire.display_bit
#check IU882.Baire.dDisplay
#print axioms IU882.Baire.dDisplay
#check IU882.Baire.dPlay
#print axioms IU882.Baire.dPlay
#check IU882.Baire.dFits
#print axioms IU882.Baire.dFits
#check IU882.Baire.dTask
#print axioms IU882.Baire.dTask
#check IU882.Baire.task_open
#print axioms IU882.Baire.task_open
#check IU882.Baire.task_dense
#print axioms IU882.Baire.task_dense
#check IU882.Baire.generic_large
#print axioms IU882.Baire.generic_large
#check IU882.Baire.eq_by_step
#print axioms IU882.Baire.eq_by_step
#check IU882.Baire.trace_tail
#print axioms IU882.Baire.trace_tail
#check IU882.Baire.realize_generic
#print axioms IU882.Baire.realize_generic
#check IU882.Baire.category_game
#print axioms IU882.Baire.category_game
#check IU882.Baire.dichotomy
#print axioms IU882.Baire.dichotomy
#check IU882.Baire.dUsual
#print axioms IU882.Baire.dUsual
#check IU882.Baire.categoryLaw
#print axioms IU882.Baire.categoryLaw
#check IU882.Baire.flipGood
#print axioms IU882.Baire.flipGood
#check IU882.Baire.sections
#print axioms IU882.Baire.sections
#check IU882.Baire.joinNear
#print axioms IU882.Baire.joinNear
#check IU882.Baire.joinGood
#print axioms IU882.Baire.joinGood
#check IU882.Baire.parts
#print axioms IU882.Baire.parts
#check IU882.Baire.bothOrders
#print axioms IU882.Baire.bothOrders
#check IU882.Baire.dEven
#print axioms IU882.Baire.dEven
#check IU882.Baire.dOdd
#print axioms IU882.Baire.dOdd
#check IU882.Baire.disjoint
#print axioms IU882.Baire.disjoint
#check IU882.Baire.interchange
#print axioms IU882.Baire.interchange
#check IU882.Baire.catBig
#print axioms IU882.Baire.catBig
#check IU882.Baire.catTwice
#print axioms IU882.Baire.catTwice
#check IU882.Baire.category_fubini
#print axioms IU882.Baire.category_fubini
#check IU882.uniform_extension
#print axioms IU882.uniform_extension
#check IU882.strict_martin_category
#print axioms IU882.strict_martin_category
#check IU882.Fair.dSub
#print axioms IU882.Fair.dSub
#check IU882.Fair.dBudget
#print axioms IU882.Fair.dBudget
#check IU882.Fair.dFull
#print axioms IU882.Fair.dFull
#check IU882.Fair.trivial_full
#print axioms IU882.Fair.trivial_full
#check IU882.Fair.mono
#print axioms IU882.Fair.mono
#check IU882.Fair.conflict
#print axioms IU882.Fair.conflict
#check IU882.Fair.triple_conflict
#print axioms IU882.Fair.triple_conflict
#check IU882.Fair.sides
#print axioms IU882.Fair.sides
#check IU882.Fair.full_law
#print axioms IU882.Fair.full_law
#check IU882.Fair.big_full
#print axioms IU882.Fair.big_full
#check IU882.Fair.test_pair
#print axioms IU882.Fair.test_pair
#check IU882.Fair.reverse
#print axioms IU882.Fair.reverse
#check IU882.Fair.fair_from_tests
#print axioms IU882.Fair.fair_from_tests
#check IU882.Fair.boundary
#print axioms IU882.Fair.boundary
#check IU882.Fair.finitePart
#print axioms IU882.Fair.finitePart
#check IU882.Fair.dSegment
#print axioms IU882.Fair.dSegment
#check IU882.Fair.dSpell
#print axioms IU882.Fair.dSpell
#check IU882.Fair.seg_spec
#print axioms IU882.Fair.seg_spec
#check IU882.Fair.seg_sub
#print axioms IU882.Fair.seg_sub
#check IU882.Fair.segAgree
#print axioms IU882.Fair.segAgree
#check IU882.Fair.sameWord
#print axioms IU882.Fair.sameWord
#check IU882.Fair.toWord
#print axioms IU882.Fair.toWord
#check IU882.Fair.fromWord
#print axioms IU882.Fair.fromWord
#check IU882.Fair.paid_hit
#print axioms IU882.Fair.paid_hit
#check IU882.Fair.hit_paid
#print axioms IU882.Fair.hit_paid
#check IU882.Fair.slot_ok
#print axioms IU882.Fair.slot_ok
#check IU882.Fair.from_slot
#print axioms IU882.Fair.from_slot
#check IU882.Fair.unpairSlot
#print axioms IU882.Fair.unpairSlot
#check IU882.Fair.subsets_index
#print axioms IU882.Fair.subsets_index
#check IU882.Fair.to_capacity
#print axioms IU882.Fair.to_capacity
#check IU882.Fair.to_budget
#print axioms IU882.Fair.to_budget
#check IU882.Fair.budget_iff
#print axioms IU882.Fair.budget_iff
#check IU882.Fair.row_matches
#print axioms IU882.Fair.row_matches
#check IU882.Fair.wrap
#print axioms IU882.Fair.wrap
#check IU882.Fair.code_iff
#print axioms IU882.Fair.code_iff
#check IU882.Fair.small_cover
#print axioms IU882.Fair.small_cover
