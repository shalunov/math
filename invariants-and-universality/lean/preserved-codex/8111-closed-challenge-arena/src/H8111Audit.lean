import H8111Shell

#check IU8111DC.TreeGame.Challenge.closed_challenge
#check IU8111DC.TreeGame.Challenge.relative_challenge
#check IU8111DC.TreeGame.Challenge.projection
#check IU8111DC.TreeGame.Challenge.arena_snoc
#check IU8111DC.TreeGame.Challenge.projection_exact
#check IU8111DC.TreeGame.Challenge.path_letter
#check IU8111DC.TreeGame.Challenge.fixing
#check IU8111DC.TreeGame.Challenge.prefix_fixed
#check IU8111DC.TreeGame.Challenge.parity_fixed
#check IU8111DC.TreeGame.Challenge.inverse_exact
#check IU8111DC.TreeGame.Challenge.canonical_residual
#check IU8111DC.TreeGame.Challenge.canonical_run
#check IU8111DC.TreeGame.Challenge.left_inverse
#check IU8111DC.TreeGame.Challenge.right_inverse
#check IU8111DC.TreeGame.Challenge.partition
#check IU8111DC.TreeGame.Challenge.payoff_iff
#check IU8111DC.TreeGame.Challenge.decide_at
#check IU8111DC.TreeGame.Challenge.determined_by_prefix
#check IU8111DC.TreeGame.Challenge.clopen
#check IU8111DC.TreeGame.Challenge.follows_certificate
#check IU8111DC.TreeGame.Challenge.Run.before
#check IU8111DC.TreeGame.Challenge.Run.after
#check IU8111DC.TreeGame.Challenge.Run.question
#check IU8111DC.TreeGame.Challenge.Run.answer
#check IU8111DC.TreeGame.Challenge.Run.supply
#check IU8111DC.TreeGame.Challenge.Run.append_iff
#check IU8111DC.TreeGame.Challenge.Run.shorten
#check IU8111DC.TreeGame.Challenge.Run.state
#check IU8111DC.TreeGame.Challenge.letter
#check IU8111DC.TreeGame.Challenge.bad_iff_failure
#check IU8111DC.TreeGame.Challenge.failure_exact
#check IU8111DC.TreeGame.Challenge.success_if_safe
#check IU8111DC.TreeGame.Challenge.failure_of_bad
#check IU8111DC.TreeGame.Challenge.answer_exists
#check IU8111DC.TreeGame.Challenge.exclusive
#check IU8111DC.TreeGame.Challenge.full_second
#check IU8111DC.TreeGame.Challenge.local_turns
#check IU8111DC.TreeGame.Challenge.second_root
#check IU8111DC.TreeGame.Challenge.Pruned.res
#check IU8111DC.TreeGame.Challenge.Pruned.path_iff
#check IU8111DC.TreeGame.Challenge.Pruned.branch
#check IU8111DC.TreeGame.Challenge.body_res
#check IU8111DC.TreeGame.Challenge.residual_move
#check IU8111DC.TreeGame.Challenge.res_nested
#check IU8111DC.TreeGame.Challenge.cylinder
#check IU8111DC.TreeGame.Challenge.long_miss
#check IU8111DC.TreeGame.Challenge.complement_code

#print IU8111DC.TreeGame.Challenge.Shell
#print IU8111DC.TreeGame.Challenge.ClosedPayoff
#print IU8111DC.TreeGame.Challenge.chart
#print IU8111DC.TreeGame.Challenge.alphabet
#print IU8111DC.TreeGame.Challenge.arena
#print IU8111DC.TreeGame.Challenge.Run
#print IU8111DC.TreeGame.Challenge.ValidAt
#print IU8111DC.TreeGame.Challenge.Rule
#print IU8111DC.TreeGame.Challenge.Second
#print IU8111DC.TreeGame.Challenge.OpponentAll
#print IU8111DC.TreeGame.Challenge.Failure
#print IU8111DC.TreeGame.Challenge.Success
#print IU8111DC.TreeGame.Challenge.Body
#print IU8111DC.TreeGame.Challenge.Miss
#print IU8111DC.TreeGame.Challenge.residual
#print IU8111DC.TreeGame.Challenge.Retains
#print IU8111DC.TreeGame.Challenge.Fixes
#print IU8111DC.TreeGame.Challenge.positive
#print IU8111DC.TreeGame.Challenge.negative
#print IU8111DC.TreeGame.Challenge.payoff

#print axioms IU8111DC.TreeGame.Challenge.Below
#print axioms IU8111DC.TreeGame.Challenge.Comparable
#print axioms IU8111DC.TreeGame.Challenge.belowD
#print axioms IU8111DC.TreeGame.Challenge.compD
#print axioms IU8111DC.TreeGame.Challenge.dcut
#print axioms IU8111DC.TreeGame.Challenge.cut_zero
#print axioms IU8111DC.TreeGame.Challenge.bottom
#print axioms IU8111DC.TreeGame.Challenge.initial
#print axioms IU8111DC.TreeGame.Challenge.same
#print axioms IU8111DC.TreeGame.Challenge.Below.transitive
#print axioms IU8111DC.TreeGame.Challenge.common
#print axioms IU8111DC.TreeGame.Challenge.linear
#print axioms IU8111DC.TreeGame.Challenge.child
#print axioms IU8111DC.TreeGame.Challenge.residual
#print axioms IU8111DC.TreeGame.Challenge.resD
#print axioms IU8111DC.TreeGame.Challenge.mem_res
#print axioms IU8111DC.TreeGame.Challenge.res_sub
#print axioms IU8111DC.TreeGame.Challenge.res_root
#print axioms IU8111DC.TreeGame.Challenge.res_nested
#print axioms IU8111DC.TreeGame.Challenge.Pruned
#print axioms IU8111DC.TreeGame.Challenge.Pruned.sub
#print axioms IU8111DC.TreeGame.Challenge.Pruned.root
#print axioms IU8111DC.TreeGame.Challenge.Pruned.closed
#print axioms IU8111DC.TreeGame.Challenge.Pruned.nextMove
#print axioms IU8111DC.TreeGame.Challenge.prunedD
#print axioms IU8111DC.TreeGame.Challenge.full_pruned
#print axioms IU8111DC.TreeGame.Challenge.Pruned.tree
#print axioms IU8111DC.TreeGame.Challenge.res_self
#print axioms IU8111DC.TreeGame.Challenge.Pruned.res
#print axioms IU8111DC.TreeGame.Challenge.Body
#print axioms IU8111DC.TreeGame.Challenge.bodyD
#print axioms IU8111DC.TreeGame.Challenge.Pruned.path_iff
#print axioms IU8111DC.TreeGame.Challenge.Pruned.branch
#print axioms IU8111DC.TreeGame.Challenge.path_order
#print axioms IU8111DC.TreeGame.Challenge.body_res
#print axioms IU8111DC.TreeGame.Challenge.OpponentAll
#print axioms IU8111DC.TreeGame.Challenge.opponentD
#print axioms IU8111DC.TreeGame.Challenge.Second
#print axioms IU8111DC.TreeGame.Challenge.secondD
#print axioms IU8111DC.TreeGame.Challenge.full_second
#print axioms IU8111DC.TreeGame.Challenge.second_own
#print axioms IU8111DC.TreeGame.Challenge.second_opponent
#print axioms IU8111DC.TreeGame.Challenge.second_root
#print axioms IU8111DC.TreeGame.Challenge.confined
#print axioms IU8111DC.TreeGame.Challenge.chart
#print axioms IU8111DC.TreeGame.Challenge.ClosedPayoff
#print axioms IU8111DC.TreeGame.Challenge.Miss
#print axioms IU8111DC.TreeGame.Challenge.missD
#print axioms IU8111DC.TreeGame.Challenge.missing
#print axioms IU8111DC.TreeGame.Challenge.missing_iff
#print axioms IU8111DC.TreeGame.Challenge.cut_shorter
#print axioms IU8111DC.TreeGame.Challenge.long_miss
#print axioms IU8111DC.TreeGame.Challenge.complement_code
#print axioms IU8111DC.TreeGame.Challenge.Success
#print axioms IU8111DC.TreeGame.Challenge.Failure
#print axioms IU8111DC.TreeGame.Challenge.Answer
#print axioms IU8111DC.TreeGame.Challenge.successD
#print axioms IU8111DC.TreeGame.Challenge.failureD
#print axioms IU8111DC.TreeGame.Challenge.answerD
#print axioms IU8111DC.TreeGame.Challenge.failure_of_bad
#print axioms IU8111DC.TreeGame.Challenge.answer_exists
#print axioms IU8111DC.TreeGame.Challenge.failure_misses
#print axioms IU8111DC.TreeGame.Challenge.exclusive
#print axioms IU8111DC.TreeGame.Challenge.Retains
#print axioms IU8111DC.TreeGame.Challenge.retainsD
#print axioms IU8111DC.TreeGame.Challenge.second_retains
#print axioms IU8111DC.TreeGame.Challenge.answer_retains
#print axioms IU8111DC.TreeGame.Challenge.ask
#print axioms IU8111DC.TreeGame.Challenge.reply
#print axioms IU8111DC.TreeGame.Challenge.finish
#print axioms IU8111DC.TreeGame.Challenge.earlier
#print axioms IU8111DC.TreeGame.Challenge.later
#print axioms IU8111DC.TreeGame.Challenge.ask_turn
#print axioms IU8111DC.TreeGame.Challenge.reply_turn
#print axioms IU8111DC.TreeGame.Challenge.Rule
#print axioms IU8111DC.TreeGame.Challenge.ruleD
#print axioms IU8111DC.TreeGame.Challenge.rule_ask
#print axioms IU8111DC.TreeGame.Challenge.rule_reply
#print axioms IU8111DC.TreeGame.Challenge.rule_plain
#print axioms IU8111DC.TreeGame.Challenge.rule_retains
#print axioms IU8111DC.TreeGame.Challenge.rule_exists
#print axioms IU8111DC.TreeGame.Challenge.alphabet
#print axioms IU8111DC.TreeGame.Challenge.letter
#print axioms IU8111DC.TreeGame.Challenge.pair_letter
#print axioms IU8111DC.TreeGame.Challenge.letter_first
#print axioms IU8111DC.TreeGame.Challenge.letter_exact
#print axioms IU8111DC.TreeGame.Challenge.plain
#print axioms IU8111DC.TreeGame.Challenge.plainD
#print axioms IU8111DC.TreeGame.Challenge.plain_exact
#print axioms IU8111DC.TreeGame.Challenge.plain_get
#print axioms IU8111DC.TreeGame.Challenge.plain_map
#print axioms IU8111DC.TreeGame.Challenge.plain_zero
#print axioms IU8111DC.TreeGame.Challenge.carried
#print axioms IU8111DC.TreeGame.Challenge.carriedD
#print axioms IU8111DC.TreeGame.Challenge.carried_zero
#print axioms IU8111DC.TreeGame.Challenge.carried_s
#print axioms IU8111DC.TreeGame.Challenge.Agrees
#print axioms IU8111DC.TreeGame.Challenge.agree_plain
#print axioms IU8111DC.TreeGame.Challenge.agree_carried
#print axioms IU8111DC.TreeGame.Challenge.plain_cut
#print axioms IU8111DC.TreeGame.Challenge.plain_step
#print axioms IU8111DC.TreeGame.Challenge.plain_snoc
#print axioms IU8111DC.TreeGame.Challenge.ValidAt
#print axioms IU8111DC.TreeGame.Challenge.Run
#print axioms IU8111DC.TreeGame.Challenge.runD
#print axioms IU8111DC.TreeGame.Challenge.run_empty
#print axioms IU8111DC.TreeGame.Challenge.inherit_at
#print axioms IU8111DC.TreeGame.Challenge.Run.shorten
#print axioms IU8111DC.TreeGame.Challenge.Run.state
#print axioms IU8111DC.TreeGame.Challenge.Run.projected
#print axioms IU8111DC.TreeGame.Challenge.Run.length
#print axioms IU8111DC.TreeGame.Challenge.Run.rule
#print axioms IU8111DC.TreeGame.Challenge.Run.forward
#print axioms IU8111DC.TreeGame.Challenge.Run.append
#print axioms IU8111DC.TreeGame.Challenge.Run.append_iff
#print axioms IU8111DC.TreeGame.Challenge.Run.supply
#print axioms IU8111DC.TreeGame.Challenge.size
#print axioms IU8111DC.TreeGame.Challenge.sizeD
#print axioms IU8111DC.TreeGame.Challenge.histories
#print axioms IU8111DC.TreeGame.Challenge.history_iff
#print axioms IU8111DC.TreeGame.Challenge.Run.node
#print axioms IU8111DC.TreeGame.Challenge.arena
#print axioms IU8111DC.TreeGame.Challenge.arena_iff
#print axioms IU8111DC.TreeGame.Challenge.arena_snoc
#print axioms IU8111DC.TreeGame.Challenge.projectNode
#print axioms IU8111DC.TreeGame.Challenge.projectionGraph
#print axioms IU8111DC.TreeGame.Challenge.projection_exact
#print axioms IU8111DC.TreeGame.Challenge.project_read
#print axioms IU8111DC.TreeGame.Challenge.projection
#print axioms IU8111DC.TreeGame.Challenge.projected_path
#print axioms IU8111DC.TreeGame.Challenge.path_run
#print axioms IU8111DC.TreeGame.Challenge.path_prefix
#print axioms IU8111DC.TreeGame.Challenge.path_letter
#print axioms IU8111DC.TreeGame.Challenge.Run.adjacent
#print axioms IU8111DC.TreeGame.Challenge.Run.propagate
#print axioms IU8111DC.TreeGame.Challenge.Run.before
#print axioms IU8111DC.TreeGame.Challenge.Run.after
#print axioms IU8111DC.TreeGame.Challenge.Run.question
#print axioms IU8111DC.TreeGame.Challenge.Run.answer
#print axioms IU8111DC.TreeGame.Challenge.Run.retained
#print axioms IU8111DC.TreeGame.Challenge.follows_certificate
#print axioms IU8111DC.TreeGame.Challenge.Yes
#print axioms IU8111DC.TreeGame.Challenge.No
#print axioms IU8111DC.TreeGame.Challenge.positive
#print axioms IU8111DC.TreeGame.Challenge.negative
#print axioms IU8111DC.TreeGame.Challenge.positive_iff
#print axioms IU8111DC.TreeGame.Challenge.negative_iff
#print axioms IU8111DC.TreeGame.Challenge.partition
#print axioms IU8111DC.TreeGame.Challenge.payoff
#print axioms IU8111DC.TreeGame.Challenge.payoff_iff
#print axioms IU8111DC.TreeGame.Challenge.decide_at
#print axioms IU8111DC.TreeGame.Challenge.determined_by_prefix
#print axioms IU8111DC.TreeGame.Challenge.clopen
#print axioms IU8111DC.TreeGame.Challenge.decoration
#print axioms IU8111DC.TreeGame.Challenge.canonical
#print axioms IU8111DC.TreeGame.Challenge.decorationD
#print axioms IU8111DC.TreeGame.Challenge.canonicalD
#print axioms IU8111DC.TreeGame.Challenge.canonical_exact
#print axioms IU8111DC.TreeGame.Challenge.canonical_get
#print axioms IU8111DC.TreeGame.Challenge.canonical_map
#print axioms IU8111DC.TreeGame.Challenge.canonical_plain
#print axioms IU8111DC.TreeGame.Challenge.canonical_residual
#print axioms IU8111DC.TreeGame.Challenge.canonical_cut
#print axioms IU8111DC.TreeGame.Challenge.ordinary_rule
#print axioms IU8111DC.TreeGame.Challenge.canonical_run
#print axioms IU8111DC.TreeGame.Challenge.left_inverse
#print axioms IU8111DC.TreeGame.Challenge.right_inverse
#print axioms IU8111DC.TreeGame.Challenge.slice
#print axioms IU8111DC.TreeGame.Challenge.slice_iff
#print axioms IU8111DC.TreeGame.Challenge.slice_cut
#print axioms IU8111DC.TreeGame.Challenge.inverseGraph
#print axioms IU8111DC.TreeGame.Challenge.inverse_exact
#print axioms IU8111DC.TreeGame.Challenge.inverse_read
#print axioms IU8111DC.TreeGame.Challenge.Fixes
#print axioms IU8111DC.TreeGame.Challenge.Fixes.forward
#print axioms IU8111DC.TreeGame.Challenge.Fixes.restricted
#print axioms IU8111DC.TreeGame.Challenge.Fixes.backward
#print axioms IU8111DC.TreeGame.Challenge.Fixes.left
#print axioms IU8111DC.TreeGame.Challenge.Fixes.right
#print axioms IU8111DC.TreeGame.Challenge.Fixes.length
#print axioms IU8111DC.TreeGame.Challenge.Fixes.initial
#print axioms IU8111DC.TreeGame.Challenge.slice_projection
#print axioms IU8111DC.TreeGame.Challenge.fixing
#print axioms IU8111DC.TreeGame.Challenge.parity_fixed
#print axioms IU8111DC.TreeGame.Challenge.prefix_fixed
#print axioms IU8111DC.TreeGame.Challenge.residual_move
#print axioms IU8111DC.TreeGame.Challenge.local_turns
#print axioms IU8111DC.TreeGame.Challenge.cylinder
#print axioms IU8111DC.TreeGame.Challenge.failure_exact
#print axioms IU8111DC.TreeGame.Challenge.bad_iff_failure
#print axioms IU8111DC.TreeGame.Challenge.success_if_safe
#print axioms IU8111DC.TreeGame.Challenge.Shell
#print axioms IU8111DC.TreeGame.Challenge.Shell.letters
#print axioms IU8111DC.TreeGame.Challenge.Shell.positions
#print axioms IU8111DC.TreeGame.Challenge.Shell.transitions
#print axioms IU8111DC.TreeGame.Challenge.Shell.fixes
#print axioms IU8111DC.TreeGame.Challenge.Shell.canonicalAt
#print axioms IU8111DC.TreeGame.Challenge.Shell.labels
#print axioms IU8111DC.TreeGame.Challenge.Shell.turns
#print axioms IU8111DC.TreeGame.Challenge.Shell.announcement
#print axioms IU8111DC.TreeGame.Challenge.Shell.response
#print axioms IU8111DC.TreeGame.Challenge.Shell.continuation
#print axioms IU8111DC.TreeGame.Challenge.Shell.exclusiveAt
#print axioms IU8111DC.TreeGame.Challenge.Shell.pullback
#print axioms IU8111DC.TreeGame.Challenge.Shell.decision
#print axioms IU8111DC.TreeGame.Challenge.Shell.topology
#print axioms IU8111DC.TreeGame.Challenge.closed_challenge
#print axioms IU8111DC.TreeGame.Challenge.relative_challenge
