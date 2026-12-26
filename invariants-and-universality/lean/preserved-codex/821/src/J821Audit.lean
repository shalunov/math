import J821Sentence
open IU16410 IU823FO IU821FO
universe u
set_option pp.universes true
set_option pp.fullNames true
set_option pp.proofs false

#check (IU821FO.printed_local_selection_821.{u} :
  ∀ M : Model.{u}, AD M → ∀ R : M.obj,
    (∀ z, M.mem z R → ∃ a b : Real M, z = M.ordered a.v b.v) →
    (∀ a : Real M, ∃ b : Real M, M.mem (M.ordered a.v b.v) R) →
    (∃ G : M.obj, ∃ C E : Real M, Borel G C ∧
      (∀ j n, ∃ e : M.obj,
        (∀ t, Slot E j n t → Level n (val M e t)) ∧
        ∀ t v, Slot E j n t → Slot E j n v → val M e t = val M e v → t = v) ∧
      ∀ a b : Real M, ¬ (∀ j, OpenAt E j a) → M.mem (M.ordered a.v b.v) G →
        M.mem (M.ordered a.v b.v) R) ∧
    (∃ G : M.obj, ∃ C D : Real M, Borel G C ∧
      (∀ j w, ∃ a : Real M, InCyl a w ∧ OpenAt D j a) ∧
      ∀ a b : Real M, (∀ j, OpenAt D j a) → M.mem (M.ordered a.v b.v) G →
        M.mem (M.ordered a.v b.v) R))
#check (IU821FO.printed_local_selection_821.{u} : ∀ M : Model.{u}, IU821FO.Printed M)
#check IU821FO.printed_local_selection_measure_821.{u}
#check IU821FO.printed_local_selection_category_821.{u}
#check IU821FO.Uniform.sentence_closed.{u}
#check IU821FO.Uniform.game_body_iff.{u}
#check IU821FO.Uniform.relation_body_iff.{u}
#check IU821FO.Uniform.games_iff.{u}
#check IU821FO.Uniform.raw_games_iff.{u}
#check IU821FO.Uniform.claims_iff.{u}
#check IU821FO.Uniform.sentence_iff.{u}
#check IU821FO.Uniform.sentence_holds.{u}
#check IU821FO.bound_iff
#check IU821FO.small_iff
#check IU821FO.level_count
#check IU821FO.copy_count
#check IU821FO.hit_count
#check IU821FO.positive_piece
#print IU823FO.Model
#print IU823FO.N
#print IU823FO.Real
#print IU823FO.Graph
#print IU823FO.Inside
#print IU823FO.AD
#print IU823FO.Wins
#print IU823FO.RawAD
#print IU823FO.RawWins
#print IU823FO.Address.Raw
#print IU823FO.Address.Seg
#print IU821FO.Printed
#print IU821FO.Typed
#print IU821FO.Total
#print IU821FO.Rel
#print IU821FO.Selection
#print IU821FO.MeasurePart
#print IU821FO.CategoryPart
#print IU821FO.Borel
#print IU821FO.Reads
#print IU821FO.OpenAt
#print IU821FO.Mark
#print IU821FO.InCyl
#print IU821FO.AllOpen
#print IU821FO.Dense
#print IU821FO.Small
#print IU821FO.Slot
#print IU821FO.Hit
#print IU821FO.Level
#print IU821FO.Cyl
#print IU821FO.charge
#print IU821FO.count
#print IU821FO.pow
#print IU821FO.stretch
#print IU821FO.Uniform.Scoped
#print IU821FO.Uniform.sentence
#print IU821FO.Uniform.U
#print IU16410.Formula.holds
set_option pp.universes false
set_option pp.fullNames false
#print axioms IU823FO.raw_ad_iff
#print axioms IU823FO.Fusion.fused
#print axioms IU823FO.Fusion.given
#print axioms IU823FO.Machine.least
#print axioms IU821FO.Agree
#print axioms IU821FO.InCyl
#print axioms IU821FO.Cyl
#print axioms IU821FO.Mark
#print axioms IU821FO.OpenAt
#print axioms IU821FO.AllOpen
#print axioms IU821FO.Dense
#print axioms IU821FO.Level
#print axioms IU821FO.Hit
#print axioms IU821FO.Slot
#print axioms IU821FO.Small
#print axioms IU821FO.Rel
#print axioms IU821FO.Typed
#print axioms IU821FO.Total
#print axioms IU821FO.Reads
#print axioms IU821FO.Borel
#print axioms IU821FO.MeasurePart
#print axioms IU821FO.CategoryPart
#print axioms IU821FO.Selection
#print axioms IU821FO.Printed
#print axioms IU821FO.allR
#print axioms IU821FO.bitD
#print axioms IU821FO.agreeD
#print axioms IU821FO.cylD
#print axioms IU821FO.inCylD
#print axioms IU821FO.markD
#print axioms IU821FO.openD
#print axioms IU821FO.allOpenD
#print axioms IU821FO.levelD
#print axioms IU821FO.relD
#print axioms IU821FO.hitD
#print axioms IU821FO.slotD
#print axioms IU821FO.smallD
#print axioms IU821FO.denseD
#print axioms IU821FO.readsD
#print axioms IU821FO.borelD
#print axioms IU821FO.typedD
#print axioms IU821FO.totalD
#print axioms IU821FO.measureD
#print axioms IU821FO.categoryD
#print axioms IU821FO.Instance821
#print axioms IU821FO.instanceD
#print axioms IU821FO.instance_formula
#print axioms IU821FO.bit_one
#print axioms IU821FO.mark_set
#print axioms IU821FO.reads_unique
#print axioms IU821FO.reads_total
#print axioms IU821FO.pair_bound
#print axioms IU821FO.read_rel
#print axioms IU821FO.graph_of_code
#print axioms IU821FO.PayDef
#print axioms IU821FO.PlaysI
#print axioms IU821FO.PlaysII
#print axioms IU821FO.payoff
#print axioms IU821FO.determine
#print axioms IU821FO.CatPay
#print axioms IU821FO.cat_def
#print axioms IU821FO.cat_strategy
#print axioms IU821FO.Agree.mono
#print axioms IU821FO.InCyl.down
#print axioms IU821FO.InCyl.transfer
#print axioms IU821FO.InCyl.same
#print axioms IU821FO.own
#print axioms IU821FO.agreeCyl
#print axioms IU821FO.realize
#print axioms IU821FO.through
#print axioms IU821FO.extensions
#print axioms IU821FO.trial
#print axioms IU821FO.guard
#print axioms IU821FO.cert
#print axioms IU821FO.trialD
#print axioms IU821FO.bank
#print axioms IU821FO.onII
#print axioms IU821FO.onI
#print axioms IU821FO.both_banks
#print axioms IU821FO.firstFit
#print axioms IU821FO.firstFitD
#print axioms IU821FO.fit_min
#print axioms IU821FO.finite_bound
#print axioms IU821FO.fit_local
#print axioms IU821FO.key
#print axioms IU821FO.chooseBlock
#print axioms IU821FO.ans
#print axioms IU821FO.shift
#print axioms IU821FO.st
#print axioms IU821FO.leftMove
#print axioms IU821FO.rightMove
#print axioms IU821FO.iiInside
#print axioms IU821FO.chooseD
#print axioms IU821FO.ansD
#print axioms IU821FO.shiftD
#print axioms IU821FO.shiftStep
#print axioms IU821FO.stD
#print axioms IU821FO.leftD
#print axioms IU821FO.rightD
#print axioms IU821FO.left_in
#print axioms IU821FO.right_in
#print axioms IU821FO.st0
#print axioms IU821FO.stS
#print axioms IU821FO.stHist
#print axioms IU821FO.stWord
#print axioms IU821FO.follows_II
#print axioms IU821FO.Good
#print axioms IU821FO.stCyl
#print axioms IU821FO.reads_input
#print axioms IU821FO.Stable
#print axioms IU821FO.stableD
#print axioms IU821FO.step_fit
#print axioms IU821FO.stable_st
#print axioms IU821FO.answer
#print axioms IU821FO.answerD
#print axioms IU821FO.stable_bit
#print axioms IU821FO.Yes
#print axioms IU821FO.code_yes
#print axioms IU821FO.restrictRow
#print axioms IU821FO.restrict_code
#print axioms IU821FO.ext_one
#print axioms IU821FO.printed_local_selection_category_821
#print axioms IU821FO.moveI
#print axioms IU821FO.moveII
#print axioms IU821FO.stepI
#print axioms IU821FO.stepII
#print axioms IU821FO.stateI
#print axioms IU821FO.stateII
#print axioms IU821FO.runI
#print axioms IU821FO.runII
#print axioms IU821FO.stI
#print axioms IU821FO.stII
#print axioms IU821FO.codeI
#print axioms IU821FO.codeII
#print axioms IU821FO.runID
#print axioms IU821FO.runIID
#print axioms IU821FO.runI_in
#print axioms IU821FO.runII_in
#print axioms IU821FO.histI
#print axioms IU821FO.histII
#print axioms IU821FO.playsI
#print axioms IU821FO.playsII
#print axioms IU821FO.Prefix
#print axioms IU821FO.stateI_pre
#print axioms IU821FO.stateII_pre
#print axioms IU821FO.I_causal
#print axioms IU821FO.II_causal
#print axioms IU821FO.DefRel
#print axioms IU821FO.row
#print axioms IU821FO.rowD
#print axioms IU821FO.inside_const
#print axioms IU821FO.choice_sequence
#print axioms IU821FO.ChoiceDef
#print axioms IU821FO.entry
#print axioms IU821FO.entryD
#print axioms IU821FO.real_choice
#print axioms IU821FO.Mask
#print axioms IU821FO.Banned
#print axioms IU821FO.finiteOpen
#print axioms IU821FO.Bound
#print axioms IU821FO.Legal
#print axioms IU821FO.exponent
#print axioms IU821FO.Safe
#print axioms IU821FO.fstReal
#print axioms IU821FO.sndReal
#print axioms IU821FO.Solovay
#print axioms IU821FO.maskD
#print axioms IU821FO.bannedD
#print axioms IU821FO.finiteOpenD
#print axioms IU821FO.finiteOpen_mark
#print axioms IU821FO.finiteOpen_eq
#print axioms IU821FO.boundD
#print axioms IU821FO.safeD
#print axioms IU821FO.fstD
#print axioms IU821FO.sndD
#print axioms IU821FO.solovay_def
#print axioms IU821FO.empty_mask
#print axioms IU821FO.empty_legal
#print axioms IU821FO.IWins
#print axioms IU821FO.IIWins
#print axioms IU821FO.solovay_determined
#print axioms IU821FO.I_correct
#print axioms IU821FO.pad
#print axioms IU821FO.pad_in
#print axioms IU821FO.FiniteAvoidance
#print axioms IU821FO.finite_avoidance
#print axioms IU821FO.Projection
#print axioms IU821FO.fst_agree
#print axioms IU821FO.pad_pre
#print axioms IU821FO.finite_failure
#print axioms IU821FO.no_batched_cover
#print axioms IU821FO.paired
#print axioms IU821FO.pairedD
#print axioms IU821FO.paired_in
#print axioms IU821FO.paired_eq
#print axioms IU821FO.danger
#print axioms IU821FO.dangerD
#print axioms IU821FO.danger_code
#print axioms IU821FO.II_legal
#print axioms IU821FO.II_cover
#print axioms IU821FO.OneOne
#print axioms IU821FO.NoCrowd
#print axioms IU821FO.squeeze
#print axioms IU821FO.no_crowd
#print axioms IU821FO.pigeon
#print axioms IU821FO.LocalPred
#print axioms IU821FO.Family
#print axioms IU821FO.Family.rep
#print axioms IU821FO.Family.up
#print axioms IU821FO.Family.test
#print axioms IU821FO.Family.fixed
#print axioms IU821FO.Bounded
#print axioms IU821FO.Lists
#print axioms IU821FO.Card
#print axioms IU821FO.count
#print axioms IU821FO.cardD
#print axioms IU821FO.countD
#print axioms IU821FO.Lists.has
#print axioms IU821FO.Lists.card
#print axioms IU821FO.index
#print axioms IU821FO.index_in
#print axioms IU821FO.Lists.recovers
#print axioms IU821FO.compose
#print axioms IU821FO.Card.le
#print axioms IU821FO.Card.subset
#print axioms IU821FO.Card.eq
#print axioms IU821FO.Card.value
#print axioms IU821FO.Card.zero
#print axioms IU821FO.Card.insert
#print axioms IU821FO.initial_count
#print axioms IU821FO.counted
#print axioms IU821FO.Card.bounded
#print axioms IU821FO.Card.one
#print axioms IU821FO.Card.map
#print axioms IU821FO.Card.add
#print axioms IU821FO.Copies
#print axioms IU821FO.extend
#print axioms IU821FO.stretch
#print axioms IU821FO.pow
#print axioms IU821FO.stretchD
#print axioms IU821FO.dblStep
#print axioms IU821FO.stretch_zero
#print axioms IU821FO.stretch_s
#print axioms IU821FO.cyl_extend
#print axioms IU821FO.cyl_eq
#print axioms IU821FO.level_zero
#print axioms IU821FO.child
#print axioms IU821FO.parent
#print axioms IU821FO.extend_inj
#print axioms IU821FO.twice
#print axioms IU821FO.level_count
#print axioms IU821FO.growPair
#print axioms IU821FO.Dcopies
#print axioms IU821FO.growPair_inj
#print axioms IU821FO.copy_count
#print axioms IU821FO.Embeds
#print axioms IU821FO.embeds_iff
#print axioms IU821FO.charge
#print axioms IU821FO.chargeD
#print axioms IU821FO.hit_pred
#print axioms IU821FO.hit_level
#print axioms IU821FO.hit_count
#print axioms IU821FO.charge_le
#print axioms IU821FO.bound_iff
#print axioms IU821FO.small_iff
#print axioms IU821FO.legal_iff
#print axioms IU821FO.add_assoc
#print axioms IU821FO.add_swap
#print axioms IU821FO.sum_mono
#print axioms IU821FO.stretch_add
#print axioms IU821FO.stretch_assoc
#print axioms IU821FO.stretch_mono
#print axioms IU821FO.stretch_lt
#print axioms IU821FO.cancel_stretch
#print axioms IU821FO.zero_stretch
#print axioms IU821FO.pow_pos
#print axioms IU821FO.finite_level
#print axioms IU821FO.minus_count
#print axioms IU821FO.union_count
#print axioms IU821FO.SeqDef
#print axioms IU821FO.Rows
#print axioms IU821FO.SeqDef.row
#print axioms IU821FO.SeqDef.rows
#print axioms IU821FO.SeqDef.size
#print axioms IU821FO.no_rows
#print axioms IU821FO.rows_card
#print axioms IU821FO.rows_s
#print axioms IU821FO.uniform_sum
#print axioms IU821FO.scaled_sum
#print axioms IU821FO.geom_sum
#print axioms IU821FO.cover_bound
#print axioms IU821FO.geom_cover
#print axioms IU821FO.sized_cover
#print axioms IU821FO.combine
#print axioms IU821FO.combined
#print axioms IU821FO.unword
#print axioms IU821FO.unwordD
#print axioms IU821FO.unword_cyl
#print axioms IU821FO.paired_pre
#print axioms IU821FO.loss
#print axioms IU821FO.oneRow
#print axioms IU821FO.layer
#print axioms IU821FO.lossD
#print axioms IU821FO.oneRowD
#print axioms IU821FO.layerD
#print axioms IU821FO.loss_level
#print axioms IU821FO.row_level
#print axioms IU821FO.layer_level
#print axioms IU821FO.layer_budget
#print axioms IU821FO.danger_bound
#print axioms IU821FO.Large
#print axioms IU821FO.first_wins
#print axioms IU821FO.Region
#print axioms IU821FO.Local
#print axioms IU821FO.slice
#print axioms IU821FO.size
#print axioms IU821FO.stage
#print axioms IU821FO.stageD
#print axioms IU821FO.stageR
#print axioms IU821FO.stageL
#print axioms IU821FO.stage_mono
#print axioms IU821FO.stage_open
#print axioms IU821FO.covered
#print axioms IU821FO.sliceD
#print axioms IU821FO.slice_local
#print axioms IU821FO.sizeD
#print axioms IU821FO.size_card
#print axioms IU821FO.size_le
#print axioms IU821FO.from_slice
#print axioms IU821FO.size_mono
#print axioms IU821FO.size_add
#print axioms IU821FO.size_succ
#print axioms IU821FO.Local.upward
#print axioms IU821FO.size_scale
#print axioms IU821FO.apart
#print axioms IU821FO.stretch_swap
#print axioms IU821FO.drop_add
#print axioms IU821FO.scaled_pow
#print axioms IU821FO.Reaches
#print axioms IU821FO.reachesD
#print axioms IU821FO.reaches_le
#print axioms IU821FO.reaches_later
#print axioms IU821FO.max_index
#print axioms IU821FO.NearStage
#print axioms IU821FO.nearD
#print axioms IU821FO.near_stage
#print axioms IU821FO.Tail
#print axioms IU821FO.tailR
#print axioms IU821FO.tailL
#print axioms IU821FO.reach_gap
#print axioms IU821FO.near_tail
#print axioms IU821FO.minim
#print axioms IU821FO.minD
#print axioms IU821FO.min_spec
#print axioms IU821FO.ExactMask
#print axioms IU821FO.exact_mask
#print axioms IU821FO.ExactMask.bans
#print axioms IU821FO.scale_le
#print axioms IU821FO.ExactMask.legal
#print axioms IU821FO.expD
#print axioms IU821FO.later_near
#print axioms IU821FO.thresholds
#print axioms IU821FO.batch
#print axioms IU821FO.batchD
#print axioms IU821FO.batchR
#print axioms IU821FO.batch_masks
#print axioms IU821FO.batches
#print axioms IU821FO.projection_positive
#print axioms IU821FO.Overt
#print axioms IU821FO.openR
#print axioms IU821FO.openO
#print axioms IU821FO.Overt.both
#print axioms IU821FO.Overt.either
#print axioms IU821FO.Local.neg
#print axioms IU821FO.Local.overt
#print axioms IU821FO.open_code
#print axioms IU821FO.solo_open
#print axioms IU821FO.Under
#print axioms IU821FO.shrink
#print axioms IU821FO.Below
#print axioms IU821FO.Optimal
#print axioms IU821FO.belowD
#print axioms IU821FO.optimalD
#print axioms IU821FO.optimal
#print axioms IU821FO.optimize
#print axioms IU821FO.Gap
#print axioms IU821FO.gapR
#print axioms IU821FO.gap_size
#print axioms IU821FO.approximate
#print axioms IU821FO.self_under
#print axioms IU821FO.truncate_open
#print axioms IU821FO.Thin
#print axioms IU821FO.Cost
#print axioms IU821FO.Thin.sub
#print axioms IU821FO.large_iff
#print axioms IU821FO.plus_bound
#print axioms IU821FO.Thin.either
#print axioms IU821FO.costD
#print axioms IU821FO.thin_sum
#print axioms IU821FO.approximate_thin
#print axioms IU821FO.Encloses
#print axioms IU821FO.response
#print axioms IU821FO.branch
#print axioms IU821FO.Env
#print axioms IU821FO.Fits
#print axioms IU821FO.Can
#print axioms IU821FO.fv
#print axioms IU821FO.enclosesD
#print axioms IU821FO.all_open
#print axioms IU821FO.optimize_env
#print axioms IU821FO.respD
#print axioms IU821FO.branchD
#print axioms IU821FO.envD
#print axioms IU821FO.fitsD
#print axioms IU821FO.canD
#print axioms IU821FO.fitsL
#print axioms IU821FO.canO
#print axioms IU821FO.fst_value
#print axioms IU821FO.can_play
#print axioms IU821FO.Pass
#print axioms IU821FO.defect
#print axioms IU821FO.start
#print axioms IU821FO.root_covers
#print axioms IU821FO.retain
#print axioms IU821FO.positive_core
#print axioms IU821FO.bestMove
#print axioms IU821FO.advance
#print axioms IU821FO.walk
#print axioms IU821FO.reply
#print axioms IU821FO.readBit
#print axioms IU821FO.bestD
#print axioms IU821FO.advStep
#print axioms IU821FO.walkD
#print axioms IU821FO.reply_in
#print axioms IU821FO.readBitD
#print axioms IU821FO.best_spec
#print axioms IU821FO.walk_s
#print axioms IU821FO.walk_env
#print axioms IU821FO.walk_history
#print axioms IU821FO.walk_safe
#print axioms IU821FO.walk_input
#print axioms IU821FO.walk_output
#print axioms IU821FO.StableWalk
#print axioms IU821FO.best_local
#print axioms IU821FO.stable_walk
#print axioms IU821FO.walk_code
#print axioms IU821FO.Piece
#print axioms IU821FO.Works
#print axioms IU821FO.pieceD
#print axioms IU821FO.worksR
#print axioms IU821FO.positive_piece
#print axioms IU821FO.Residual
#print axioms IU821FO.Trunc
#print axioms IU821FO.residualR
#print axioms IU821FO.truncD
#print axioms IU821FO.closed_inside
#print axioms IU821FO.merge
#print axioms IU821FO.best_pieces
#print axioms IU821FO.thin_residual
#print axioms IU821FO.conull_bank
#print axioms IU821FO.choose_bits
#print axioms IU821FO.PieceTest
#print axioms IU821FO.PieceRow
#print axioms IU821FO.rowsD
#print axioms IU821FO.rowsO
#print axioms IU821FO.Active
#print axioms IU821FO.active_exists
#print axioms IU821FO.active_unique
#print axioms IU821FO.paste
#print axioms IU821FO.printed_local_selection_measure_821
#print axioms IU821FO.printed_local_selection_821
#print axioms IU821FO.Uniform.E
#print axioms IU821FO.Uniform.tail
#print axioms IU821FO.Uniform.top
#print axioms IU821FO.Uniform.ren
#print axioms IU821FO.Uniform.Scoped
#print axioms IU821FO.Uniform.ren_scoped
#print axioms IU821FO.Uniform.ren_holds
#print axioms IU821FO.Uniform.U
#print axioms IU821FO.Uniform.T
#print axioms IU821FO.Uniform.U.imp
#print axioms IU821FO.Uniform.U.neg
#print axioms IU821FO.Uniform.U.change
#print axioms IU821FO.Uniform.U.and
#print axioms IU821FO.Uniform.U.or
#print axioms IU821FO.Uniform.U.iff
#print axioms IU821FO.Uniform.U.rename
#print axioms IU821FO.Uniform.U.up
#print axioms IU821FO.Uniform.U.all
#print axioms IU821FO.Uniform.U.ex
#print axioms IU821FO.Uniform.T.at
#print axioms IU821FO.Uniform.T.up
#print axioms IU821FO.Uniform.T.eq
#print axioms IU821FO.Uniform.T.mem
#print axioms IU821FO.Uniform.T.pick
#print axioms IU821FO.Uniform.T.spec
#print axioms IU821FO.Uniform.T.byMem
#print axioms IU821FO.Uniform.T.pair
#print axioms IU821FO.Uniform.T.ord
#print axioms IU821FO.Uniform.T.su
#print axioms IU821FO.Uniform.T.s
#print axioms IU821FO.Uniform.T.empty
#print axioms IU821FO.Uniform.U.induct
#print axioms IU821FO.Uniform.U.sub
#print axioms IU821FO.Uniform.T.omega
#print axioms IU821FO.Uniform.T.read
#print axioms IU821FO.Uniform.T.ite
#print axioms IU821FO.Uniform.B
#print axioms IU821FO.Uniform.R
#print axioms IU821FO.Uniform.B.v
#print axioms IU821FO.Uniform.R.v
#print axioms IU821FO.Uniform.B.up
#print axioms IU821FO.Uniform.R.up
#print axioms IU821FO.Uniform.B.zero
#print axioms IU821FO.Uniform.B.s
#print axioms IU821FO.Uniform.B.one
#print axioms IU821FO.Uniform.B.eq
#print axioms IU821FO.Uniform.B.lt
#print axioms IU821FO.Uniform.B.le
#print axioms IU821FO.Uniform.B.norm
#print axioms IU821FO.Uniform.B.val
#print axioms IU821FO.Uniform.view_mem
#print axioms IU821FO.Uniform.R.view
#print axioms IU821FO.Uniform.U.allN
#print axioms IU821FO.Uniform.U.exN
#print axioms IU821FO.Uniform.U.allR
#print axioms IU821FO.Uniform.U.exR
#print axioms IU821FO.Uniform.B.pick
#print axioms IU821FO.Uniform.B.rename
#print axioms IU821FO.Uniform.U.trace
#print axioms IU821FO.Uniform.B.iter
#print axioms IU821FO.Uniform.B.plus
#print axioms IU821FO.Uniform.B.pred
#print axioms IU821FO.Uniform.B.tri
#print axioms IU821FO.Uniform.B.cp
#print axioms IU821FO.Uniform.B.lo
#print axioms IU821FO.Uniform.B.hi
#print axioms IU821FO.Uniform.B.bit
#print axioms IU821FO.Uniform.B.bool
#print axioms IU821FO.Uniform.B.look
#print axioms IU821FO.Uniform.B.cyl
#print axioms IU821FO.Uniform.B.history
#print axioms IU821FO.Uniform.U.graph
#print axioms IU821FO.Uniform.U.play
#print axioms IU821FO.Uniform.U.admissible
#print axioms IU821FO.Uniform.U.wins
#print axioms IU821FO.Uniform.U.game
#print axioms IU821FO.Uniform.gameFormula
#print axioms IU821FO.Uniform.U.cyl
#print axioms IU821FO.Uniform.U.mark
#print axioms IU821FO.Uniform.U.openAt
#print axioms IU821FO.Uniform.U.allOpen
#print axioms IU821FO.Uniform.U.dense
#print axioms IU821FO.Uniform.U.level
#print axioms IU821FO.Uniform.U.hit
#print axioms IU821FO.Uniform.U.slot
#print axioms IU821FO.Uniform.U.small
#print axioms IU821FO.Uniform.U.rel
#print axioms IU821FO.Uniform.U.reads
#print axioms IU821FO.Uniform.U.borel
#print axioms IU821FO.Uniform.U.typed
#print axioms IU821FO.Uniform.U.total
#print axioms IU821FO.Uniform.U.measure
#print axioms IU821FO.Uniform.U.category
#print axioms IU821FO.Uniform.U.instance821
#print axioms IU821FO.Uniform.relationFormula
#print axioms IU821FO.Uniform.gameBody
#print axioms IU821FO.Uniform.relationBody
#print axioms IU821FO.Uniform.sentence
#print axioms IU821FO.Uniform.sentence_closed
#print axioms IU821FO.Uniform.game_body_iff
#print axioms IU821FO.Uniform.relation_body_iff
#print axioms IU821FO.Uniform.games_iff
#print axioms IU821FO.Uniform.raw_games_iff
#print axioms IU821FO.Uniform.claims_iff
#print axioms IU821FO.Uniform.sentence_iff
#print axioms IU821FO.Uniform.sentence_holds
