import IU863Excess
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option pp.universes true
#print IU863.Labels.Undecoded
#check IU863.Labels.cofinal_of_counterexample
#check IU863.Labels.localize
#print IU863.Printed
#print IU863.Success
#check IU863.selector_excludes_core
#print IU863.Labels.Match
#print IU863.Labels.CountableFibers
#print IU863.Labels.Tagged
#print IU821FO.Borel
#print IU863.AE

#print IU863.FiniteObstruction
#check IU863.trim_dmap
#check IU863.trim_atomless
#check IU863.Labels.numbered_inverse
#check IU863.Labels.Prefix.common_table
#check IU863.Labels.Masking.omissions_large
#check IU863.Labels.tables_of_selector
#check IU863.Labels.cofinal_tables
#print IU863.Labels.Masking.FailingTables
#print IU863.Labels.Masking.Constrained
#print IU863.Labels.Prefix.ReadsProgram
#print IU863.Labels.Vote.Coherent
#print IU863.Labels.Vote.Payload
#check IU863.Labels.Vote.unique
#check IU863.Labels.Search.Universal.child
#check IU863.Labels.Search.sound
#check IU863.Labels.Search.payload_computes
#check IU863.Labels.Search.no_uncomputed
#print IU863.Labels.Vote.Dies
#check IU863.Labels.Vote.dies_iff
#check IU863.Labels.Vote.finite_loss
#print IU863.Labels.Vote.Out
#print IU863.Labels.Vote.Accept
#print IU863.Labels.Vote.Many
#print IU863.Labels.Vote.Rule
#print IU863.Labels.Vote.Miss
#print IU863.Labels.Vote.Excess
#check IU863.Labels.Vote.Rule.apply
#check IU863.Labels.finite_excess_of_undecoded
#check IU863.Labels.finite_excess_of_selector
#check IU863.Labels.finite_excess_of_counterexample

#print axioms IU863.Labels.Chart.allAt
#print axioms IU863.Labels.Chart.root
#print axioms IU863.Labels.Chart.yes
#print axioms IU863.Labels.Chart.no
#print axioms IU863.Labels.Chart.wordAt
#print axioms IU863.Labels.Chart.key
#print axioms IU863.Labels.Chart.allD
#print axioms IU863.Labels.Chart.keyD
#print axioms IU863.Labels.Chart.Near
#print axioms IU863.Labels.Chart.nearD
#print axioms IU863.Labels.Chart.Near.mono
#print axioms IU863.Labels.Chart.Near.symm
#print axioms IU863.Labels.Chart.Near.trans
#print axioms IU863.Labels.Chart.Near.agree
#print axioms IU863.Labels.Chart.name
#print axioms IU863.Labels.Chart.nameD
#print axioms IU863.Labels.Chart.keyIn
#print axioms IU863.Labels.Chart.same_name
#print axioms IU863.Labels.Chart.root_ok
#print axioms IU863.Labels.Chart.yes_ok
#print axioms IU863.Labels.Chart.no_ok
#print axioms IU863.Labels.Chart.word_ok
#print axioms IU863.Labels.Chart.Cluster
#print axioms IU863.Labels.Chart.Cluster.good
#print axioms IU863.Labels.Chart.Cluster.positive
#print axioms IU863.Labels.Chart.Cluster.negative
#print axioms IU863.Labels.Chart.Inverse
#print axioms IU863.Labels.Chart.inverseD
#print axioms IU863.Labels.Chart.Cluster.inverse
#print axioms IU863.Labels.Chart.Crowded
#print axioms IU863.Labels.Chart.Deriv
#print axioms IU863.Labels.Chart.Meet
#print axioms IU863.Labels.Chart.System
#print axioms IU863.Labels.Chart.Stage
#print axioms IU863.Labels.Chart.crowdedD
#print axioms IU863.Labels.Chart.derivD
#print axioms IU863.Labels.Chart.systemD
#print axioms IU863.Labels.Chart.stageD'
#print axioms IU863.Labels.Chart.deriv_exists
#print axioms IU863.Labels.Chart.meet_exists
#print axioms IU863.Labels.Chart.Deriv.sub
#print axioms IU863.Labels.Chart.Deriv.mono
#print axioms IU863.Labels.Chart.Stage.succ
#print axioms IU863.Labels.Chart.stageMeet
#print axioms IU863.Labels.Chart.Stage.ind
#print axioms IU863.Labels.Chart.Gap
#print axioms IU863.Labels.Chart.reverse_gap
#print axioms IU863.Labels.Chart.stage_gap
#print axioms IU863.Labels.Chart.comparable
#print axioms IU863.Labels.Chart.last_stage
#print axioms IU863.Labels.Chart.node
#print axioms IU863.Labels.Chart.nodeD
#print axioms IU863.Labels.Chart.Advance
#print axioms IU863.Labels.Chart.advanceD
#print axioms IU863.Labels.Chart.advance
#print axioms IU863.Labels.Chart.stepAdvance
#print axioms IU863.Labels.Chart.Roster
#print axioms IU863.Labels.Chart.Roster.advance_ok
#print axioms IU863.Labels.Chart.Run
#print axioms IU863.Labels.Chart.Roster.run
#print axioms IU863.Labels.Chart.Run.keeps
#print axioms IU863.Labels.Chart.Run.escapes
#print axioms IU863.Labels.Chart.isolated
#print axioms IU863.Labels.Chart.Carrier
#print axioms IU863.Labels.Chart.carrierD
#print axioms IU863.Labels.Chart.carrier_exists
#print axioms IU863.Labels.Chart.Carrier.holds
#print axioms IU863.Labels.Chart.Alone
#print axioms IU863.Labels.Chart.Label
#print axioms IU863.Labels.Chart.aloneD
#print axioms IU863.Labels.Chart.labelD
#print axioms IU863.Labels.Chart.label_exists
#print axioms IU863.Labels.Chart.label_inj
#print axioms IU863.Labels.Chart.tag
#print axioms IU863.Labels.Chart.tagD
#print axioms IU863.Labels.Chart.tag_spec
#print axioms IU863.Labels.Chart.recover
#print axioms IU863.Labels.Chart.recoverD
#print axioms IU863.Labels.Chart.recover_label
#print axioms IU863.Labels.numbered_inverse
#print axioms IU863.Labels.Prefix.Often
#print axioms IU863.Labels.Prefix.oftenD
#print axioms IU863.Labels.Prefix.move
#print axioms IU863.Labels.Prefix.stepMove
#print axioms IU863.Labels.Prefix.Desc
#print axioms IU863.Labels.Prefix.Often.step
#print axioms IU863.Labels.Prefix.Often.prefix
#print axioms IU863.Labels.Prefix.compact
#print axioms IU863.Labels.Prefix.BiDef
#print axioms IU863.Labels.Prefix.compact_pair
#print axioms IU863.Labels.Prefix.out
#print axioms IU863.Labels.Prefix.recd
#print axioms IU863.Labels.Prefix.label
#print axioms IU863.Labels.Prefix.outD
#print axioms IU863.Labels.Prefix.recdD
#print axioms IU863.Labels.Prefix.labelD
#print axioms IU863.Labels.Prefix.out_eq
#print axioms IU863.Labels.Prefix.out_rel
#print axioms IU863.Labels.Prefix.tagged
#print axioms IU863.Labels.Prefix.Numeric
#print axioms IU863.Labels.Prefix.panel
#print axioms IU863.Labels.Prefix.panelD
#print axioms IU863.Labels.Prefix.TableGraph
#print axioms IU863.Labels.Prefix.panel_graph
#print axioms IU863.Labels.Prefix.panel_piece
#print axioms IU863.Labels.Prefix.ConstantNear
#print axioms IU863.Labels.Prefix.Domain
#print axioms IU863.Labels.Prefix.panel_domain
#print axioms IU863.Labels.Prefix.Patch
#print axioms IU863.Labels.Prefix.domainD
#print axioms IU863.Labels.Prefix.closed_domain
#print axioms IU863.Labels.Prefix.Diverge
#print axioms IU863.Labels.Prefix.divergeD
#print axioms IU863.Labels.Prefix.Patch.constant
#print axioms IU863.Labels.Prefix.Patch.bounded
#print axioms IU863.Labels.Prefix.Patch.width
#print axioms IU863.Labels.Prefix.WorksAt
#print axioms IU863.Labels.Prefix.worksAtD
#print axioms IU863.Labels.Prefix.WorksAt.upward
#print axioms IU863.Labels.Prefix.Patch.common
#print axioms IU863.Labels.Prefix.slot
#print axioms IU863.Labels.Prefix.Fill
#print axioms IU863.Labels.Prefix.fillD
#print axioms IU863.Labels.Prefix.fill_unique
#print axioms IU863.Labels.Prefix.lookup
#print axioms IU863.Labels.Prefix.lookup_computes
#print axioms IU863.Labels.Prefix.make_table
#print axioms IU863.Labels.Prefix.ReadsProgram
#print axioms IU863.Labels.Prefix.program_of_le
#print axioms IU863.Labels.Prefix.ReadsProgram.correct
#print axioms IU863.Labels.Prefix.ReadsProgram.unique
#print axioms IU863.Labels.Prefix.rowV
#print axioms IU863.Labels.Prefix.executionV
#print axioms IU863.Labels.Prefix.programD
#print axioms IU863.Labels.Prefix.Packet
#print axioms IU863.Labels.Prefix.ticket
#print axioms IU863.Labels.Prefix.packetD
#print axioms IU863.Labels.Prefix.ticketD
#print axioms IU863.Labels.Prefix.packet_exists
#print axioms IU863.Labels.Prefix.Moves
#print axioms IU863.Labels.Prefix.instructions
#print axioms IU863.Labels.Prefix.instructionsD
#print axioms IU863.Labels.Prefix.step
#print axioms IU863.Labels.Prefix.step_computable
#print axioms IU863.Labels.Prefix.Correct
#print axioms IU863.Labels.Prefix.common_table
#print axioms IU863.Labels.Masking.coords
#print axioms IU863.Labels.Masking.left
#print axioms IU863.Labels.Masking.right
#print axioms IU863.Labels.Masking.swap
#print axioms IU863.Labels.Masking.row
#print axioms IU863.Labels.Masking.mix
#print axioms IU863.Labels.Masking.mask
#print axioms IU863.Labels.Masking.leftD
#print axioms IU863.Labels.Masking.rightD
#print axioms IU863.Labels.Masking.rowD
#print axioms IU863.Labels.Masking.mixD
#print axioms IU863.Labels.Masking.maskD
#print axioms IU863.Labels.Masking.swapD
#print axioms IU863.Labels.Masking.left_bit
#print axioms IU863.Labels.Masking.right_bit
#print axioms IU863.Labels.Masking.left_join
#print axioms IU863.Labels.Masking.right_join
#print axioms IU863.Labels.Masking.split_join
#print axioms IU863.Labels.Masking.left_le
#print axioms IU863.Labels.Masking.right_le
#print axioms IU863.Labels.Masking.mix_comp
#print axioms IU863.Labels.Masking.mix_bit
#print axioms IU863.Labels.Masking.mask_twice
#print axioms IU863.Labels.Masking.swap_twice
#print axioms IU863.Labels.Masking.mask_le
#print axioms IU863.Labels.Masking.swap_le
#print axioms IU863.Labels.Masking.mask_degree
#print axioms IU863.Labels.Masking.swap_degree
#print axioms IU863.Labels.Masking.row_le
#print axioms IU863.Labels.Masking.split_agree
#print axioms IU863.Labels.Masking.join_agree
#print axioms IU863.Labels.Masking.mask_agree
#print axioms IU863.Labels.Masking.swap_agree
#print axioms IU863.Labels.Masking.EvenPermutation
#print axioms IU863.Labels.Masking.flip_perm
#print axioms IU863.Labels.Masking.swap_perm
#print axioms IU863.Labels.Masking.cell
#print axioms IU863.Labels.Masking.EvenPermutation.cell_cyl
#print axioms IU863.Labels.Masking.EvenPermutation.count
#print axioms IU863.Labels.Masking.pull_back
#print axioms IU863.Labels.Masking.thin_pull
#print axioms IU863.Labels.Masking.Four
#print axioms IU863.Labels.Masking.four_cost
#print axioms IU863.Labels.Masking.avoids
#print axioms IU863.Labels.Masking.four_exists
#print axioms IU863.Labels.Masking.inc
#print axioms IU863.Labels.Masking.dec
#print axioms IU863.Labels.Masking.inc_ev
#print axioms IU863.Labels.Masking.dec_inc
#print axioms IU863.Labels.Masking.inc_dec
#print axioms IU863.Labels.Masking.top
#print axioms IU863.Labels.Masking.pushCol
#print axioms IU863.Labels.Masking.tailCol
#print axioms IU863.Labels.Masking.flip
#print axioms IU863.Labels.Masking.tail_push
#print axioms IU863.Labels.Masking.top_push
#print axioms IU863.Labels.Masking.push_tail
#print axioms IU863.Labels.Masking.flip_twice
#print axioms IU863.Labels.Masking.expands_except
#print axioms IU863.Labels.Masking.top_comp
#print axioms IU863.Labels.Masking.flip_comp
#print axioms IU863.Labels.Masking.inc_comp
#print axioms IU863.Labels.Masking.dec_comp
#print axioms IU863.Labels.Masking.up
#print axioms IU863.Labels.Masking.down
#print axioms IU863.Labels.Masking.roll
#print axioms IU863.Labels.Masking.move
#print axioms IU863.Labels.Masking.roll_comp
#print axioms IU863.Labels.Masking.roll_bit
#print axioms IU863.Labels.Masking.move_degree
#print axioms IU863.Labels.Masking.moveD
#print axioms IU863.Labels.Masking.Plan
#print axioms IU863.Labels.Masking.plan_mask
#print axioms IU863.Labels.Masking.Plan.next
#print axioms IU863.Labels.Masking.Plan.bit
#print axioms IU863.Labels.Masking.Omission
#print axioms IU863.Labels.Masking.taggedD
#print axioms IU863.Labels.Masking.omissionD
#print axioms IU863.Labels.Masking.matching
#print axioms IU863.Labels.Masking.right_of_success
#print axioms IU863.Labels.Masking.both_halves
#print axioms IU863.Labels.Masking.loosen
#print axioms IU863.Labels.Masking.omissions_large
#print axioms IU863.Labels.Masking.Node
#print axioms IU863.Labels.Masking.Node.leading
#print axioms IU863.Labels.Masking.Node.child
#print axioms IU863.Labels.Masking.first_answer
#print axioms IU863.Labels.Masking.mark
#print axioms IU863.Labels.Masking.At
#print axioms IU863.Labels.Masking.atD
#print axioms IU863.Labels.Masking.node_set
#print axioms IU863.Labels.Masking.Run
#print axioms IU863.Labels.Masking.Lost
#print axioms IU863.Labels.Masking.lostD
#print axioms IU863.Labels.Masking.omission_lost
#print axioms IU863.Labels.Masking.run_of_table
#print axioms IU863.Labels.Masking.FailingTables
#print axioms IU863.Labels.Masking.failing_tables
#print axioms IU863.Labels.Masking.Constrained
#print axioms IU863.Labels.Masking.constrained
#print axioms IU863.Labels.tables_of_selector
#print axioms IU863.Labels.cofinal_tables
#print axioms IU863.Labels.Vote.Many
#print axioms IU863.Labels.Vote.interval
#print axioms IU863.Labels.Vote.overlap
#print axioms IU863.Labels.Vote.Many.map
#print axioms IU863.Labels.Vote.key
#print axioms IU863.Labels.Vote.Entry
#print axioms IU863.Labels.Vote.Descent
#print axioms IU863.Labels.Vote.Coherent
#print axioms IU863.Labels.Vote.Payload
#print axioms IU863.Labels.Vote.Compare
#print axioms IU863.Labels.Vote.compareD
#print axioms IU863.Labels.Vote.agree_all
#print axioms IU863.Labels.Vote.unique
#print axioms IU863.Labels.Vote.Live
#print axioms IU863.Labels.Vote.Dies
#print axioms IU863.Labels.Vote.planD
#print axioms IU863.Labels.Vote.Holds
#print axioms IU863.Labels.Vote.holdsD
#print axioms IU863.Labels.Vote.lift
#print axioms IU863.Labels.Vote.coherent_of_live
#print axioms IU863.Labels.Vote.live_payload
#print axioms IU863.Labels.Vote.Uncomputed
#print axioms IU863.Labels.Vote.split_loss
#print axioms IU863.Labels.Vote.Barrier
#print axioms IU863.Labels.Vote.split_tables
#print axioms IU863.Labels.split_undecoded
#print axioms IU863.Labels.split_counterexample
#print axioms IU863.Labels.Search.sign
#print axioms IU863.Labels.Search.sign_iff
#print axioms IU863.Labels.Search.Test
#print axioms IU863.Labels.Search.Test.pull
#print axioms IU863.Labels.Search.Test.form
#print axioms IU863.Labels.Search.Test.eq
#print axioms IU863.Labels.Search.Test.lt
#print axioms IU863.Labels.Search.Test.neg
#print axioms IU863.Labels.Search.Test.and
#print axioms IU863.Labels.Search.Test.or
#print axioms IU863.Labels.Search.checkAll
#print axioms IU863.Labels.Search.checkAll_iff
#print axioms IU863.Labels.Search.Test.all
#print axioms IU863.Labels.Search.Found
#print axioms IU863.Labels.Search.Union
#print axioms IU863.Labels.Search.Growing
#print axioms IU863.Labels.Search.Pos
#print axioms IU863.Labels.Search.Pos.run
#print axioms IU863.Labels.Search.Pos.form
#print axioms IU863.Labels.Search.Pos.base
#print axioms IU863.Labels.Search.Pos.fact
#print axioms IU863.Labels.Search.Pos.and
#print axioms IU863.Labels.Search.Pos.or
#print axioms IU863.Labels.Search.Pos.all
#print axioms IU863.Labels.Search.foundTest
#print axioms IU863.Labels.Search.addFact
#print axioms IU863.Labels.Search.agenda
#print axioms IU863.Labels.Search.Pos.update
#print axioms IU863.Labels.Search.Pos.stepD
#print axioms IU863.Labels.Search.Pos.computable
#print axioms IU863.Labels.Search.Pos.found_next
#print axioms IU863.Labels.Search.Pos.growing
#print axioms IU863.Labels.Search.Pos.Provable
#print axioms IU863.Labels.Search.Pos.insert
#print axioms IU863.Labels.Search.Pos.endForm
#print axioms IU863.Labels.Search.Pos.elim
#print axioms IU863.Labels.Search.Pos.unfold
#print axioms IU863.Labels.Search.Pos.output
#print axioms IU863.Labels.Search.Pos.eq
#print axioms IU863.Labels.Search.Pos.ne
#print axioms IU863.Labels.Search.Pos.lt
#print axioms IU863.Labels.Search.Pos.pull
#print axioms IU863.Labels.Search.rewind
#print axioms IU863.Labels.Search.codeAt
#print axioms IU863.Labels.Search.code_comp
#print axioms IU863.Labels.Search.rewind_s
#print axioms IU863.Labels.Search.code_pack
#print axioms IU863.Labels.Search.reg
#print axioms IU863.Labels.Search.sub
#print axioms IU863.Labels.Search.addr
#print axioms IU863.Labels.Search.Raw
#print axioms IU863.Labels.Search.Read
#print axioms IU863.Labels.Search.Op
#print axioms IU863.Labels.Search.Fire
#print axioms IU863.Labels.Search.Engine
#print axioms IU863.Labels.Search.Universal
#print axioms IU863.Labels.Search.op_pos
#print axioms IU863.Labels.Search.fire_pos
#print axioms IU863.Labels.Search.engine_pos
#print axioms IU863.Labels.Search.Exact
#print axioms IU863.Labels.Search.iter_word
#print axioms IU863.Labels.Search.minim_word
#print axioms IU863.Labels.Search.entryIn
#print axioms IU863.Labels.Search.row_succ_equiv
#print axioms IU863.Labels.Search.row_zero_not_succ
#print axioms IU863.Labels.Search.row_one_eq
#print axioms IU863.Labels.Search.op_exact
#print axioms IU863.Labels.Search.Universal.machine
#print axioms IU863.Labels.Search.Universal.child
#print axioms IU863.Labels.Search.Universal.root
#print axioms IU863.Labels.Search.Universal.left
#print axioms IU863.Labels.Search.Universal.right
#print axioms IU863.Labels.Search.Poll
#print axioms IU863.Labels.Search.poll_iff
#print axioms IU863.Labels.Search.Canon
#print axioms IU863.Labels.Search.canon_eq
#print axioms IU863.Labels.Search.canon_comp
#print axioms IU863.Labels.Search.tally
#print axioms IU863.Labels.Search.Say
#print axioms IU863.Labels.Search.Next
#print axioms IU863.Labels.Search.send
#print axioms IU863.Labels.Search.Ballot
#print axioms IU863.Labels.Search.ballot_zero
#print axioms IU863.Labels.Search.ballot_succ
#print axioms IU863.Labels.Search.unpack
#print axioms IU863.Labels.Search.unpack_pos
#print axioms IU863.Labels.Search.Rules
#print axioms IU863.Labels.Search.rules_pos
#print axioms IU863.Labels.Search.Complete
#print axioms IU863.Labels.Search.Answers
#print axioms IU863.Labels.Search.answer_forms
#print axioms IU863.Labels.Search.answer_machine
#print axioms IU863.Labels.Search.answer_complete
#print axioms IU863.Labels.Search.Sound
#print axioms IU863.Labels.Search.exactD
#print axioms IU863.Labels.Search.soundD
#print axioms IU863.Labels.Search.sound
#print axioms IU863.Labels.Search.payload_computes
#print axioms IU863.Labels.Search.no_uncomputed
#print axioms IU863.Labels.Vote.triples
#print axioms IU863.Labels.Vote.Truncated
#print axioms IU863.Labels.Vote.Pass
#print axioms IU863.Labels.Vote.moveX
#print axioms IU863.Labels.Vote.truncD
#print axioms IU863.Labels.Vote.passD
#print axioms IU863.Labels.Vote.pass_zero
#print axioms IU863.Labels.Vote.pass_next
#print axioms IU863.Labels.Vote.pass_prev
#print axioms IU863.Labels.Vote.pass_mono
#print axioms IU863.Labels.Vote.Always
#print axioms IU863.Labels.Vote.alwaysD
#print axioms IU863.Labels.Vote.always_rel
#print axioms IU863.Labels.Vote.cutoff
#print axioms IU863.Labels.Vote.always_live
#print axioms IU863.Labels.Vote.live_always
#print axioms IU863.Labels.Vote.dies_iff
#print axioms IU863.Labels.Vote.move_modulus
#print axioms IU863.Labels.Vote.back
#print axioms IU863.Labels.Vote.Width
#print axioms IU863.Labels.Vote.width
#print axioms IU863.Labels.Vote.Error
#print axioms IU863.Labels.Vote.errorD
#print axioms IU863.Labels.Vote.errorR
#print axioms IU863.Labels.Vote.errorLocal
#print axioms IU863.Labels.Vote.error_mono
#print axioms IU863.Labels.Vote.finite_loss
#print axioms IU863.Labels.Vote.Width.up
#print axioms IU863.Labels.Vote.widthD
#print axioms IU863.Labels.Vote.width_all
#print axioms IU863.Labels.Vote.Out
#print axioms IU863.Labels.Vote.Accept
#print axioms IU863.Labels.Vote.word_for
#print axioms IU863.Labels.Vote.out_word
#print axioms IU863.Labels.Vote.accept_word
#print axioms IU863.Labels.Vote.Rule
#print axioms IU863.Labels.Vote.Miss
#print axioms IU863.Labels.Vote.Excess
#print axioms IU863.Labels.Vote.make_rule
#print axioms IU863.Labels.Vote.excess
#print axioms IU863.Labels.Vote.Rule.apply
#print axioms IU863.Labels.finite_excess_of_undecoded
#print axioms IU863.Labels.finite_excess_of_selector
#print axioms IU863.Labels.finite_excess_of_counterexample

open Lean in
run_cmd do
  let env ← getEnv
  let names : List (Name × Name) := [
    (`IU863.Labels.Chart.allAt,`IU863Chart),
    (`IU863.Labels.Chart.root,`IU863Chart),
    (`IU863.Labels.Chart.yes,`IU863Chart),
    (`IU863.Labels.Chart.no,`IU863Chart),
    (`IU863.Labels.Chart.wordAt,`IU863Chart),
    (`IU863.Labels.Chart.key,`IU863Chart),
    (`IU863.Labels.Chart.allD,`IU863Chart),
    (`IU863.Labels.Chart.keyD,`IU863Chart),
    (`IU863.Labels.Chart.Near,`IU863Chart),
    (`IU863.Labels.Chart.nearD,`IU863Chart),
    (`IU863.Labels.Chart.Near.mono,`IU863Chart),
    (`IU863.Labels.Chart.Near.symm,`IU863Chart),
    (`IU863.Labels.Chart.Near.trans,`IU863Chart),
    (`IU863.Labels.Chart.Near.agree,`IU863Chart),
    (`IU863.Labels.Chart.name,`IU863Chart),
    (`IU863.Labels.Chart.nameD,`IU863Chart),
    (`IU863.Labels.Chart.keyIn,`IU863Chart),
    (`IU863.Labels.Chart.same_name,`IU863Chart),
    (`IU863.Labels.Chart.root_ok,`IU863Chart),
    (`IU863.Labels.Chart.yes_ok,`IU863Chart),
    (`IU863.Labels.Chart.no_ok,`IU863Chart),
    (`IU863.Labels.Chart.word_ok,`IU863Chart),
    (`IU863.Labels.Chart.Cluster,`IU863Chart),
    (`IU863.Labels.Chart.Cluster.good,`IU863Chart),
    (`IU863.Labels.Chart.Cluster.positive,`IU863Chart),
    (`IU863.Labels.Chart.Cluster.negative,`IU863Chart),
    (`IU863.Labels.Chart.Inverse,`IU863Chart),
    (`IU863.Labels.Chart.inverseD,`IU863Chart),
    (`IU863.Labels.Chart.Cluster.inverse,`IU863Chart),
    (`IU863.Labels.Chart.Crowded,`IU863Derivatives),
    (`IU863.Labels.Chart.Deriv,`IU863Derivatives),
    (`IU863.Labels.Chart.Meet,`IU863Derivatives),
    (`IU863.Labels.Chart.System,`IU863Derivatives),
    (`IU863.Labels.Chart.Stage,`IU863Derivatives),
    (`IU863.Labels.Chart.crowdedD,`IU863Derivatives),
    (`IU863.Labels.Chart.derivD,`IU863Derivatives),
    (`IU863.Labels.Chart.systemD,`IU863Derivatives),
    (`IU863.Labels.Chart.stageD',`IU863Derivatives),
    (`IU863.Labels.Chart.deriv_exists,`IU863Derivatives),
    (`IU863.Labels.Chart.meet_exists,`IU863Derivatives),
    (`IU863.Labels.Chart.Deriv.sub,`IU863Derivatives),
    (`IU863.Labels.Chart.Deriv.mono,`IU863Derivatives),
    (`IU863.Labels.Chart.Stage.succ,`IU863Derivatives),
    (`IU863.Labels.Chart.stageMeet,`IU863Derivatives),
    (`IU863.Labels.Chart.Stage.ind,`IU863Derivatives),
    (`IU863.Labels.Chart.Gap,`IU863Derivatives),
    (`IU863.Labels.Chart.reverse_gap,`IU863Derivatives),
    (`IU863.Labels.Chart.stage_gap,`IU863Derivatives),
    (`IU863.Labels.Chart.comparable,`IU863Derivatives),
    (`IU863.Labels.Chart.last_stage,`IU863Derivatives),
    (`IU863.Labels.Chart.node,`IU863Escape),
    (`IU863.Labels.Chart.nodeD,`IU863Escape),
    (`IU863.Labels.Chart.Advance,`IU863Escape),
    (`IU863.Labels.Chart.advanceD,`IU863Escape),
    (`IU863.Labels.Chart.advance,`IU863Escape),
    (`IU863.Labels.Chart.stepAdvance,`IU863Escape),
    (`IU863.Labels.Chart.Roster,`IU863Escape),
    (`IU863.Labels.Chart.Roster.advance_ok,`IU863Escape),
    (`IU863.Labels.Chart.Run,`IU863Escape),
    (`IU863.Labels.Chart.Roster.run,`IU863Escape),
    (`IU863.Labels.Chart.Run.keeps,`IU863Escape),
    (`IU863.Labels.Chart.Run.escapes,`IU863Escape),
    (`IU863.Labels.Chart.isolated,`IU863Escape),
    (`IU863.Labels.Chart.Carrier,`IU863Numbering),
    (`IU863.Labels.Chart.carrierD,`IU863Numbering),
    (`IU863.Labels.Chart.carrier_exists,`IU863Numbering),
    (`IU863.Labels.Chart.Carrier.holds,`IU863Numbering),
    (`IU863.Labels.Chart.Alone,`IU863Numbering),
    (`IU863.Labels.Chart.Label,`IU863Numbering),
    (`IU863.Labels.Chart.aloneD,`IU863Numbering),
    (`IU863.Labels.Chart.labelD,`IU863Numbering),
    (`IU863.Labels.Chart.label_exists,`IU863Numbering),
    (`IU863.Labels.Chart.label_inj,`IU863Numbering),
    (`IU863.Labels.Chart.tag,`IU863Numbering),
    (`IU863.Labels.Chart.tagD,`IU863Numbering),
    (`IU863.Labels.Chart.tag_spec,`IU863Numbering),
    (`IU863.Labels.Chart.recover,`IU863Numbering),
    (`IU863.Labels.Chart.recoverD,`IU863Numbering),
    (`IU863.Labels.Chart.recover_label,`IU863Numbering),
    (`IU863.Labels.numbered_inverse,`IU863Numbering),
    (`IU863.Labels.Prefix.Often,`IU863Cluster),
    (`IU863.Labels.Prefix.oftenD,`IU863Cluster),
    (`IU863.Labels.Prefix.move,`IU863Cluster),
    (`IU863.Labels.Prefix.stepMove,`IU863Cluster),
    (`IU863.Labels.Prefix.Desc,`IU863Cluster),
    (`IU863.Labels.Prefix.Often.step,`IU863Cluster),
    (`IU863.Labels.Prefix.Often.prefix,`IU863Cluster),
    (`IU863.Labels.Prefix.compact,`IU863Cluster),
    (`IU863.Labels.Prefix.BiDef,`IU863Cluster),
    (`IU863.Labels.Prefix.compact_pair,`IU863Cluster),
    (`IU863.Labels.Prefix.out,`IU863Panel),
    (`IU863.Labels.Prefix.recd,`IU863Panel),
    (`IU863.Labels.Prefix.label,`IU863Panel),
    (`IU863.Labels.Prefix.outD,`IU863Panel),
    (`IU863.Labels.Prefix.recdD,`IU863Panel),
    (`IU863.Labels.Prefix.labelD,`IU863Panel),
    (`IU863.Labels.Prefix.out_eq,`IU863Panel),
    (`IU863.Labels.Prefix.out_rel,`IU863Panel),
    (`IU863.Labels.Prefix.tagged,`IU863Panel),
    (`IU863.Labels.Prefix.Numeric,`IU863Panel),
    (`IU863.Labels.Prefix.panel,`IU863Panel),
    (`IU863.Labels.Prefix.panelD,`IU863Panel),
    (`IU863.Labels.Prefix.TableGraph,`IU863Panel),
    (`IU863.Labels.Prefix.panel_graph,`IU863Panel),
    (`IU863.Labels.Prefix.panel_piece,`IU863Panel),
    (`IU863.Labels.Prefix.ConstantNear,`IU863Panel),
    (`IU863.Labels.Prefix.Domain,`IU863Panel),
    (`IU863.Labels.Prefix.panel_domain,`IU863Panel),
    (`IU863.Labels.Prefix.Patch,`IU863Modulus),
    (`IU863.Labels.Prefix.domainD,`IU863Modulus),
    (`IU863.Labels.Prefix.closed_domain,`IU863Modulus),
    (`IU863.Labels.Prefix.Diverge,`IU863Modulus),
    (`IU863.Labels.Prefix.divergeD,`IU863Modulus),
    (`IU863.Labels.Prefix.Patch.constant,`IU863Modulus),
    (`IU863.Labels.Prefix.Patch.bounded,`IU863Modulus),
    (`IU863.Labels.Prefix.Patch.width,`IU863Modulus),
    (`IU863.Labels.Prefix.WorksAt,`IU863Modulus),
    (`IU863.Labels.Prefix.worksAtD,`IU863Modulus),
    (`IU863.Labels.Prefix.WorksAt.upward,`IU863Modulus),
    (`IU863.Labels.Prefix.Patch.common,`IU863Modulus),
    (`IU863.Labels.Prefix.slot,`IU863Lookup),
    (`IU863.Labels.Prefix.Fill,`IU863Lookup),
    (`IU863.Labels.Prefix.fillD,`IU863Lookup),
    (`IU863.Labels.Prefix.fill_unique,`IU863Lookup),
    (`IU863.Labels.Prefix.lookup,`IU863Lookup),
    (`IU863.Labels.Prefix.lookup_computes,`IU863Lookup),
    (`IU863.Labels.Prefix.make_table,`IU863Lookup),
    (`IU863.Labels.Prefix.ReadsProgram,`IU863Transitions),
    (`IU863.Labels.Prefix.program_of_le,`IU863Transitions),
    (`IU863.Labels.Prefix.ReadsProgram.correct,`IU863Transitions),
    (`IU863.Labels.Prefix.ReadsProgram.unique,`IU863Transitions),
    (`IU863.Labels.Prefix.rowV,`IU863Transitions),
    (`IU863.Labels.Prefix.executionV,`IU863Transitions),
    (`IU863.Labels.Prefix.programD,`IU863Transitions),
    (`IU863.Labels.Prefix.Packet,`IU863Transitions),
    (`IU863.Labels.Prefix.ticket,`IU863Transitions),
    (`IU863.Labels.Prefix.packetD,`IU863Transitions),
    (`IU863.Labels.Prefix.ticketD,`IU863Transitions),
    (`IU863.Labels.Prefix.packet_exists,`IU863Transitions),
    (`IU863.Labels.Prefix.Moves,`IU863Transitions),
    (`IU863.Labels.Prefix.instructions,`IU863Transitions),
    (`IU863.Labels.Prefix.instructionsD,`IU863Transitions),
    (`IU863.Labels.Prefix.step,`IU863Transitions),
    (`IU863.Labels.Prefix.step_computable,`IU863Transitions),
    (`IU863.Labels.Prefix.Correct,`IU863Transitions),
    (`IU863.Labels.Prefix.common_table,`IU863Transitions),
    (`IU863.Labels.Masking.coords,`IU863Masks),
    (`IU863.Labels.Masking.left,`IU863Masks),
    (`IU863.Labels.Masking.right,`IU863Masks),
    (`IU863.Labels.Masking.swap,`IU863Masks),
    (`IU863.Labels.Masking.row,`IU863Masks),
    (`IU863.Labels.Masking.mix,`IU863Masks),
    (`IU863.Labels.Masking.mask,`IU863Masks),
    (`IU863.Labels.Masking.leftD,`IU863Masks),
    (`IU863.Labels.Masking.rightD,`IU863Masks),
    (`IU863.Labels.Masking.rowD,`IU863Masks),
    (`IU863.Labels.Masking.mixD,`IU863Masks),
    (`IU863.Labels.Masking.maskD,`IU863Masks),
    (`IU863.Labels.Masking.swapD,`IU863Masks),
    (`IU863.Labels.Masking.left_bit,`IU863Masks),
    (`IU863.Labels.Masking.right_bit,`IU863Masks),
    (`IU863.Labels.Masking.left_join,`IU863Masks),
    (`IU863.Labels.Masking.right_join,`IU863Masks),
    (`IU863.Labels.Masking.split_join,`IU863Masks),
    (`IU863.Labels.Masking.left_le,`IU863Masks),
    (`IU863.Labels.Masking.right_le,`IU863Masks),
    (`IU863.Labels.Masking.mix_comp,`IU863Masks),
    (`IU863.Labels.Masking.mix_bit,`IU863Masks),
    (`IU863.Labels.Masking.mask_twice,`IU863Masks),
    (`IU863.Labels.Masking.swap_twice,`IU863Masks),
    (`IU863.Labels.Masking.mask_le,`IU863Masks),
    (`IU863.Labels.Masking.swap_le,`IU863Masks),
    (`IU863.Labels.Masking.mask_degree,`IU863Masks),
    (`IU863.Labels.Masking.swap_degree,`IU863Masks),
    (`IU863.Labels.Masking.row_le,`IU863Masks),
    (`IU863.Labels.Masking.split_agree,`IU863Masks),
    (`IU863.Labels.Masking.join_agree,`IU863Masks),
    (`IU863.Labels.Masking.mask_agree,`IU863Masks),
    (`IU863.Labels.Masking.swap_agree,`IU863Masks),
    (`IU863.Labels.Masking.EvenPermutation,`IU863Preserve),
    (`IU863.Labels.Masking.flip_perm,`IU863Preserve),
    (`IU863.Labels.Masking.swap_perm,`IU863Preserve),
    (`IU863.Labels.Masking.cell,`IU863Preserve),
    (`IU863.Labels.Masking.EvenPermutation.cell_cyl,`IU863Preserve),
    (`IU863.Labels.Masking.EvenPermutation.count,`IU863Preserve),
    (`IU863.Labels.Masking.pull_back,`IU863Preserve),
    (`IU863.Labels.Masking.thin_pull,`IU863Preserve),
    (`IU863.Labels.Masking.Four,`IU863Preserve),
    (`IU863.Labels.Masking.four_cost,`IU863Preserve),
    (`IU863.Labels.Masking.avoids,`IU863Preserve),
    (`IU863.Labels.Masking.four_exists,`IU863Preserve),
    (`IU863.Labels.Masking.inc,`IU863Shift),
    (`IU863.Labels.Masking.dec,`IU863Shift),
    (`IU863.Labels.Masking.inc_ev,`IU863Shift),
    (`IU863.Labels.Masking.dec_inc,`IU863Shift),
    (`IU863.Labels.Masking.inc_dec,`IU863Shift),
    (`IU863.Labels.Masking.top,`IU863Shift),
    (`IU863.Labels.Masking.pushCol,`IU863Shift),
    (`IU863.Labels.Masking.tailCol,`IU863Shift),
    (`IU863.Labels.Masking.flip,`IU863Shift),
    (`IU863.Labels.Masking.tail_push,`IU863Shift),
    (`IU863.Labels.Masking.top_push,`IU863Shift),
    (`IU863.Labels.Masking.push_tail,`IU863Shift),
    (`IU863.Labels.Masking.flip_twice,`IU863Shift),
    (`IU863.Labels.Masking.expands_except,`IU863Shift),
    (`IU863.Labels.Masking.top_comp,`IU863Shift),
    (`IU863.Labels.Masking.flip_comp,`IU863Shift),
    (`IU863.Labels.Masking.inc_comp,`IU863Shift),
    (`IU863.Labels.Masking.dec_comp,`IU863Shift),
    (`IU863.Labels.Masking.up,`IU863Shift),
    (`IU863.Labels.Masking.down,`IU863Shift),
    (`IU863.Labels.Masking.roll,`IU863Shift),
    (`IU863.Labels.Masking.move,`IU863Shift),
    (`IU863.Labels.Masking.roll_comp,`IU863Shift),
    (`IU863.Labels.Masking.roll_bit,`IU863Shift),
    (`IU863.Labels.Masking.move_degree,`IU863Shift),
    (`IU863.Labels.Masking.moveD,`IU863Shift),
    (`IU863.Labels.Masking.Plan,`IU863Shift),
    (`IU863.Labels.Masking.plan_mask,`IU863Shift),
    (`IU863.Labels.Masking.Plan.next,`IU863Shift),
    (`IU863.Labels.Masking.Plan.bit,`IU863Shift),
    (`IU863.Labels.Masking.Omission,`IU863Omission),
    (`IU863.Labels.Masking.taggedD,`IU863Omission),
    (`IU863.Labels.Masking.omissionD,`IU863Omission),
    (`IU863.Labels.Masking.matching,`IU863Omission),
    (`IU863.Labels.Masking.right_of_success,`IU863Omission),
    (`IU863.Labels.Masking.both_halves,`IU863Omission),
    (`IU863.Labels.Masking.loosen,`IU863Omission),
    (`IU863.Labels.Masking.omissions_large,`IU863Omission),
    (`IU863.Labels.Masking.Node,`IU863Omission),
    (`IU863.Labels.Masking.Node.leading,`IU863Omission),
    (`IU863.Labels.Masking.Node.child,`IU863Omission),
    (`IU863.Labels.Masking.first_answer,`IU863Omission),
    (`IU863.Labels.Masking.mark,`IU863Run),
    (`IU863.Labels.Masking.At,`IU863Run),
    (`IU863.Labels.Masking.atD,`IU863Run),
    (`IU863.Labels.Masking.node_set,`IU863Run),
    (`IU863.Labels.Masking.Run,`IU863Run),
    (`IU863.Labels.Masking.Lost,`IU863Run),
    (`IU863.Labels.Masking.lostD,`IU863Run),
    (`IU863.Labels.Masking.omission_lost,`IU863Run),
    (`IU863.Labels.Masking.run_of_table,`IU863Run),
    (`IU863.Labels.Masking.FailingTables,`IU863Run),
    (`IU863.Labels.Masking.failing_tables,`IU863Run),
    (`IU863.Labels.Masking.Constrained,`IU863Run),
    (`IU863.Labels.Masking.constrained,`IU863Run),
    (`IU863.Labels.tables_of_selector,`IU863Run),
    (`IU863.Labels.cofinal_tables,`IU863Run),
    (`IU863.Labels.Vote.Many,`IU863Vote),
    (`IU863.Labels.Vote.interval,`IU863Vote),
    (`IU863.Labels.Vote.overlap,`IU863Vote),
    (`IU863.Labels.Vote.Many.map,`IU863Vote),
    (`IU863.Labels.Vote.key,`IU863Vote),
    (`IU863.Labels.Vote.Entry,`IU863Vote),
    (`IU863.Labels.Vote.Descent,`IU863Vote),
    (`IU863.Labels.Vote.Coherent,`IU863Vote),
    (`IU863.Labels.Vote.Payload,`IU863Vote),
    (`IU863.Labels.Vote.Compare,`IU863Vote),
    (`IU863.Labels.Vote.compareD,`IU863Vote),
    (`IU863.Labels.Vote.agree_all,`IU863Vote),
    (`IU863.Labels.Vote.unique,`IU863Vote),
    (`IU863.Labels.Vote.Live,`IU863LiftVote),
    (`IU863.Labels.Vote.Dies,`IU863LiftVote),
    (`IU863.Labels.Vote.planD,`IU863LiftVote),
    (`IU863.Labels.Vote.Holds,`IU863LiftVote),
    (`IU863.Labels.Vote.holdsD,`IU863LiftVote),
    (`IU863.Labels.Vote.lift,`IU863LiftVote),
    (`IU863.Labels.Vote.coherent_of_live,`IU863LiftVote),
    (`IU863.Labels.Vote.live_payload,`IU863LiftVote),
    (`IU863.Labels.Vote.Uncomputed,`IU863LiftVote),
    (`IU863.Labels.Vote.split_loss,`IU863LiftVote),
    (`IU863.Labels.Vote.Barrier,`IU863LiftVote),
    (`IU863.Labels.Vote.split_tables,`IU863LiftVote),
    (`IU863.Labels.split_undecoded,`IU863LiftVote),
    (`IU863.Labels.split_counterexample,`IU863LiftVote),
    (`IU863.Labels.Search.sign,`IU863TestsN),
    (`IU863.Labels.Search.sign_iff,`IU863TestsN),
    (`IU863.Labels.Search.Test,`IU863TestsN),
    (`IU863.Labels.Search.Test.pull,`IU863TestsN),
    (`IU863.Labels.Search.Test.form,`IU863TestsN),
    (`IU863.Labels.Search.Test.eq,`IU863TestsN),
    (`IU863.Labels.Search.Test.lt,`IU863TestsN),
    (`IU863.Labels.Search.Test.neg,`IU863TestsN),
    (`IU863.Labels.Search.Test.and,`IU863TestsN),
    (`IU863.Labels.Search.Test.or,`IU863TestsN),
    (`IU863.Labels.Search.checkAll,`IU863TestsN),
    (`IU863.Labels.Search.checkAll_iff,`IU863TestsN),
    (`IU863.Labels.Search.Test.all,`IU863TestsN),
    (`IU863.Labels.Search.Found,`IU863Positive),
    (`IU863.Labels.Search.Union,`IU863Positive),
    (`IU863.Labels.Search.Growing,`IU863Positive),
    (`IU863.Labels.Search.Pos,`IU863Positive),
    (`IU863.Labels.Search.Pos.run,`IU863Positive),
    (`IU863.Labels.Search.Pos.form,`IU863Positive),
    (`IU863.Labels.Search.Pos.base,`IU863Positive),
    (`IU863.Labels.Search.Pos.fact,`IU863Positive),
    (`IU863.Labels.Search.Pos.and,`IU863Positive),
    (`IU863.Labels.Search.Pos.or,`IU863Positive),
    (`IU863.Labels.Search.Pos.all,`IU863Positive),
    (`IU863.Labels.Search.foundTest,`IU863Agenda),
    (`IU863.Labels.Search.addFact,`IU863Agenda),
    (`IU863.Labels.Search.agenda,`IU863Agenda),
    (`IU863.Labels.Search.Pos.update,`IU863Agenda),
    (`IU863.Labels.Search.Pos.stepD,`IU863Agenda),
    (`IU863.Labels.Search.Pos.computable,`IU863Agenda),
    (`IU863.Labels.Search.Pos.found_next,`IU863Agenda),
    (`IU863.Labels.Search.Pos.growing,`IU863Agenda),
    (`IU863.Labels.Search.Pos.Provable,`IU863Agenda),
    (`IU863.Labels.Search.Pos.insert,`IU863Agenda),
    (`IU863.Labels.Search.Pos.endForm,`IU863Agenda),
    (`IU863.Labels.Search.Pos.elim,`IU863Agenda),
    (`IU863.Labels.Search.Pos.unfold,`IU863Search),
    (`IU863.Labels.Search.Pos.output,`IU863Search),
    (`IU863.Labels.Search.Pos.eq,`IU863Search),
    (`IU863.Labels.Search.Pos.ne,`IU863Search),
    (`IU863.Labels.Search.Pos.lt,`IU863Search),
    (`IU863.Labels.Search.Pos.pull,`IU863Search),
    (`IU863.Labels.Search.rewind,`IU863Search),
    (`IU863.Labels.Search.codeAt,`IU863Search),
    (`IU863.Labels.Search.code_comp,`IU863Search),
    (`IU863.Labels.Search.rewind_s,`IU863Search),
    (`IU863.Labels.Search.code_pack,`IU863Search),
    (`IU863.Labels.Search.reg,`IU863MachineStep),
    (`IU863.Labels.Search.sub,`IU863MachineStep),
    (`IU863.Labels.Search.addr,`IU863MachineStep),
    (`IU863.Labels.Search.Raw,`IU863MachineStep),
    (`IU863.Labels.Search.Read,`IU863MachineStep),
    (`IU863.Labels.Search.Op,`IU863MachineStep),
    (`IU863.Labels.Search.Fire,`IU863MachineStep),
    (`IU863.Labels.Search.Engine,`IU863MachineStep),
    (`IU863.Labels.Search.Universal,`IU863MachineStep),
    (`IU863.Labels.Search.op_pos,`IU863MachineStep),
    (`IU863.Labels.Search.fire_pos,`IU863MachineStep),
    (`IU863.Labels.Search.engine_pos,`IU863MachineStep),
    (`IU863.Labels.Search.Exact,`IU863MachineRow),
    (`IU863.Labels.Search.iter_word,`IU863MachineRow),
    (`IU863.Labels.Search.minim_word,`IU863MachineRow),
    (`IU863.Labels.Search.entryIn,`IU863MachineRow),
    (`IU863.Labels.Search.row_succ_equiv,`IU863MachineRow),
    (`IU863.Labels.Search.row_zero_not_succ,`IU863MachineRow),
    (`IU863.Labels.Search.row_one_eq,`IU863MachineRow),
    (`IU863.Labels.Search.op_exact,`IU863MachineRow),
    (`IU863.Labels.Search.Universal.machine,`IU863MachineChain),
    (`IU863.Labels.Search.Universal.child,`IU863MachineChain),
    (`IU863.Labels.Search.Universal.root,`IU863MachineChain),
    (`IU863.Labels.Search.Universal.left,`IU863MachineChain),
    (`IU863.Labels.Search.Universal.right,`IU863MachineChain),
    (`IU863.Labels.Search.Poll,`IU863Ballot),
    (`IU863.Labels.Search.poll_iff,`IU863Ballot),
    (`IU863.Labels.Search.Canon,`IU863Ballot),
    (`IU863.Labels.Search.canon_eq,`IU863Ballot),
    (`IU863.Labels.Search.canon_comp,`IU863Ballot),
    (`IU863.Labels.Search.tally,`IU863Ballot),
    (`IU863.Labels.Search.Say,`IU863Ballot),
    (`IU863.Labels.Search.Next,`IU863Ballot),
    (`IU863.Labels.Search.send,`IU863Ballot),
    (`IU863.Labels.Search.Ballot,`IU863Ballot),
    (`IU863.Labels.Search.ballot_zero,`IU863Ballot),
    (`IU863.Labels.Search.ballot_succ,`IU863Ballot),
    (`IU863.Labels.Search.unpack,`IU863Dovetail),
    (`IU863.Labels.Search.unpack_pos,`IU863Dovetail),
    (`IU863.Labels.Search.Rules,`IU863Dovetail),
    (`IU863.Labels.Search.rules_pos,`IU863Dovetail),
    (`IU863.Labels.Search.Complete,`IU863Dovetail),
    (`IU863.Labels.Search.Answers,`IU863Dovetail),
    (`IU863.Labels.Search.answer_forms,`IU863Dovetail),
    (`IU863.Labels.Search.answer_machine,`IU863Dovetail),
    (`IU863.Labels.Search.answer_complete,`IU863Dovetail),
    (`IU863.Labels.Search.Sound,`IU863Decoder),
    (`IU863.Labels.Search.exactD,`IU863Decoder),
    (`IU863.Labels.Search.soundD,`IU863Decoder),
    (`IU863.Labels.Search.sound,`IU863Decoder),
    (`IU863.Labels.Search.payload_computes,`IU863Decoder),
    (`IU863.Labels.Search.no_uncomputed,`IU863Decoder),
    (`IU863.Labels.Vote.triples,`IU863Depth),
    (`IU863.Labels.Vote.Truncated,`IU863Depth),
    (`IU863.Labels.Vote.Pass,`IU863Depth),
    (`IU863.Labels.Vote.moveX,`IU863Depth),
    (`IU863.Labels.Vote.truncD,`IU863Depth),
    (`IU863.Labels.Vote.passD,`IU863Depth),
    (`IU863.Labels.Vote.pass_zero,`IU863Depth),
    (`IU863.Labels.Vote.pass_next,`IU863Depth),
    (`IU863.Labels.Vote.pass_prev,`IU863Depth),
    (`IU863.Labels.Vote.pass_mono,`IU863Depth),
    (`IU863.Labels.Vote.Always,`IU863Survival),
    (`IU863.Labels.Vote.alwaysD,`IU863Survival),
    (`IU863.Labels.Vote.always_rel,`IU863Survival),
    (`IU863.Labels.Vote.cutoff,`IU863Survival),
    (`IU863.Labels.Vote.always_live,`IU863Survival),
    (`IU863.Labels.Vote.live_always,`IU863Survival),
    (`IU863.Labels.Vote.dies_iff,`IU863Survival),
    (`IU863.Labels.Vote.move_modulus,`IU863LocalVote),
    (`IU863.Labels.Vote.back,`IU863LocalVote),
    (`IU863.Labels.Vote.Width,`IU863LocalVote),
    (`IU863.Labels.Vote.width,`IU863LocalVote),
    (`IU863.Labels.Vote.Error,`IU863LocalVote),
    (`IU863.Labels.Vote.errorD,`IU863LocalVote),
    (`IU863.Labels.Vote.errorR,`IU863LocalVote),
    (`IU863.Labels.Vote.errorLocal,`IU863LocalVote),
    (`IU863.Labels.Vote.error_mono,`IU863LocalVote),
    (`IU863.Labels.Vote.finite_loss,`IU863LevelError),
    (`IU863.Labels.Vote.Width.up,`IU863LevelError),
    (`IU863.Labels.Vote.widthD,`IU863LevelError),
    (`IU863.Labels.Vote.width_all,`IU863LevelError),
    (`IU863.Labels.Vote.Out,`IU863FiniteBoard),
    (`IU863.Labels.Vote.Accept,`IU863FiniteBoard),
    (`IU863.Labels.Vote.word_for,`IU863FiniteBoard),
    (`IU863.Labels.Vote.out_word,`IU863FiniteBoard),
    (`IU863.Labels.Vote.accept_word,`IU863FiniteBoard),
    (`IU863.Labels.Vote.Rule,`IU863FiniteBoard),
    (`IU863.Labels.Vote.Miss,`IU863FiniteBoard),
    (`IU863.Labels.Vote.Excess,`IU863FiniteBoard),
    (`IU863.Labels.Vote.make_rule,`IU863FiniteBoard),
    (`IU863.Labels.Vote.excess,`IU863Excess),
    (`IU863.Labels.Vote.Rule.apply,`IU863Excess),
    (`IU863.Labels.finite_excess_of_undecoded,`IU863Excess),
    (`IU863.Labels.finite_excess_of_selector,`IU863Excess),
    (`IU863.Labels.finite_excess_of_counterexample,`IU863Excess)]
  for (name, expected) in names do
    let some idx := env.getModuleIdxFor? name | throwError "missing declaration {name}"
    let owner := env.header.moduleNames[idx.toNat]!
    unless owner == expected do throwError "wrong owner for {name}"
    logInfo m!"{name} owned by {owner}"
  if env.contains `IU863.printed_inverse_fibers_8_6_3 then
    throwError "unexpected whole endpoint"
  logInfo "IU863.printed_inverse_fibers_8_6_3 absent (partial)"
