import Z8111Result

#check IU8111DC.TreeGame.Challenge.fixed_announcement
#check IU8111DC.TreeGame.Challenge.fixed_at_ask
#check IU8111DC.TreeGame.Challenge.relative_fixed_announcement
#check IU8111DC.TreeGame.Challenge.closed_challenge
#check IU8111DC.TreeGame.Challenge.second_root
#check IU8111DC.TreeGame.Challenge.answer_exists
#check IU8111DC.TreeGame.Challenge.rule_reply
#check IU8111DC.TreeGame.residual_open_reachability
#check IU8111DC.TreeGame.Reachability.Stable.strategy
#check IU8111DC.TreeGame.Reachability.Stable.lower
#check IU8111DC.TreeGame.Reachability.Descending.at_turn
#check IU8111DC.TreeGame.Challenge.Fixed.announce
#check IU8111DC.TreeGame.Challenge.Fixed.read_prefix
#check IU8111DC.TreeGame.Challenge.Fixed.Announcement.same
#check IU8111DC.TreeGame.Challenge.Fixed.Announcement.match_iff
#check IU8111DC.TreeGame.Challenge.Fixed.Announcement.extension
#check IU8111DC.TreeGame.Challenge.Fixed.Announcement.fair
#check IU8111DC.TreeGame.Challenge.Fixed.Announcement.original
#check IU8111DC.TreeGame.Challenge.Fixed.Announcement.respond
#check IU8111DC.TreeGame.Challenge.Fixed.Announcement.reply_iff
#check IU8111DC.TreeGame.Challenge.Fixed.Shared.next
#check IU8111DC.TreeGame.Challenge.Fixed.Shared.agree
#check IU8111DC.TreeGame.Challenge.Fixed.seenD
#check IU8111DC.TreeGame.Challenge.Fixed.activeD
#check IU8111DC.TreeGame.Challenge.Fixed.guardedD
#check IU8111DC.TreeGame.Challenge.Fixed.kept_iff
#check IU8111DC.TreeGame.Challenge.Fixed.Guarded.initial
#check IU8111DC.TreeGame.Challenge.Fixed.Guarded.snoc_iff
#check IU8111DC.TreeGame.Challenge.Fixed.through_stem
#check IU8111DC.TreeGame.Challenge.Fixed.step
#check IU8111DC.TreeGame.Challenge.Fixed.step_after
#check IU8111DC.TreeGame.Challenge.Fixed.stem_agreement
#check IU8111DC.TreeGame.Challenge.Fixed.pruned
#check IU8111DC.TreeGame.Challenge.Fixed.first_false
#check IU8111DC.TreeGame.Challenge.Fixed.Control.parity
#check IU8111DC.TreeGame.Challenge.Fixed.Announcement.control
#check IU8111DC.TreeGame.Challenge.Fixed.Control.pruning
#check IU8111DC.TreeGame.Challenge.Fixed.Control.prefix
#check IU8111DC.TreeGame.Challenge.Fixed.Control.after_stem
#check IU8111DC.TreeGame.Challenge.Fixed.Control.one
#check IU8111DC.TreeGame.Challenge.Fixed.Control.finite_step
#check IU8111DC.TreeGame.Challenge.Fixed.Control.inside
#check IU8111DC.TreeGame.Challenge.Fixed.Control.drop
#check IU8111DC.TreeGame.Challenge.Fixed.Control.free
#check IU8111DC.TreeGame.Challenge.Fixed.Control.any_before
#check IU8111DC.TreeGame.Challenge.Fixed.Control.local_all
#check IU8111DC.TreeGame.Challenge.Fixed.Control.forced
#check IU8111DC.TreeGame.Challenge.Fixed.Control.earlier
#check IU8111DC.TreeGame.Challenge.Fixed.Control.path_drop
#check IU8111DC.TreeGame.Challenge.Fixed.Control.hit
#check IU8111DC.TreeGame.Challenge.Fixed.Control.hit_on_entry
#check IU8111DC.TreeGame.Challenge.Fixed.Announcement.quasi
#check IU8111DC.TreeGame.Challenge.Fixed.Quasi.immediate
#check IU8111DC.TreeGame.Challenge.Fixed.Shared.fixed
#check IU8111DC.TreeGame.Challenge.Fixed.FixedOffer.hit_matched

#print IU8111DC.TreeGame.Strategy
#print IU8111DC.TreeGame.Legal
#print IU8111DC.TreeGame.Turn
#print IU8111DC.TreeGame.Challenge.Second
#print IU8111DC.TreeGame.Challenge.Rule
#print IU8111DC.TreeGame.Challenge.missing
#print IU8111DC.TreeGame.Challenge.Miss
#print IU8111DC.TreeGame.Reachability.Stable
#print IU8111DC.TreeGame.Reachability.Descending
#print IU8111DC.TreeGame.Reachability.Lower
#print IU8111DC.TreeGame.Challenge.Fixed.Announcement
#print IU8111DC.TreeGame.Challenge.Fixed.Matched
#print IU8111DC.TreeGame.Challenge.Fixed.Shared
#print IU8111DC.TreeGame.Challenge.Fixed.CanAnswer
#print IU8111DC.TreeGame.Challenge.Fixed.Seen
#print IU8111DC.TreeGame.Challenge.Fixed.Active
#print IU8111DC.TreeGame.Challenge.Fixed.Guarded
#print IU8111DC.TreeGame.Challenge.Fixed.kept
#print IU8111DC.TreeGame.Challenge.Fixed.Permits
#print IU8111DC.TreeGame.Challenge.Fixed.Control
#print IU8111DC.TreeGame.Challenge.Fixed.Quasi
#print IU8111DC.TreeGame.Challenge.Fixed.FixedOffer

#check IU8111DC.Reach.no_descent
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.prefix_node
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.prefix_length
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.inverse
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.canonical_node
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.domain
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.length
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.projects
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.plain_node
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.retained
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.chosen
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.legal
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.announced
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.successor
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.next_node
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.next_length
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.next_plain
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.next_projects
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.next_carried
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.stem
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.stem_length
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.stem_legal
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.second
#print axioms IU8111DC.TreeGame.Challenge.Fixed.announce
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Matched
#print axioms IU8111DC.TreeGame.Challenge.Fixed.cut_agrees
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.same
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.match_iff
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Shared
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Shared.readback
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Shared.matched
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Shared.repeat_at
#print axioms IU8111DC.TreeGame.Challenge.Fixed.read_prefix
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.extension
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.original
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.fair
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.reply_iff
#print axioms IU8111DC.TreeGame.Challenge.Fixed.CanAnswer
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.respond
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Shared.next
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Seen
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Active
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Guarded
#print axioms IU8111DC.TreeGame.Challenge.Fixed.kept
#print axioms IU8111DC.TreeGame.Challenge.Fixed.seenD
#print axioms IU8111DC.TreeGame.Challenge.Fixed.activeD
#print axioms IU8111DC.TreeGame.Challenge.Fixed.guardedD
#print axioms IU8111DC.TreeGame.Challenge.Fixed.kept_iff
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Seen.start
#print axioms IU8111DC.TreeGame.Challenge.Fixed.before
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Seen.current
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Seen.on_cut
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Guarded.initial
#print axioms IU8111DC.TreeGame.Challenge.Fixed.untriggered
#print axioms IU8111DC.TreeGame.Challenge.Fixed.through_stem
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Permits
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Guarded.snoc_iff
#print axioms IU8111DC.TreeGame.Challenge.Fixed.step
#print axioms IU8111DC.TreeGame.Challenge.Fixed.step_after
#print axioms IU8111DC.TreeGame.Challenge.Fixed.stem_agreement
#print axioms IU8111DC.TreeGame.Challenge.Fixed.pruned
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.tree
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.at_stem
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.length
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.stable
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.selected
#print axioms IU8111DC.TreeGame.Challenge.Fixed.first_false
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.parity
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.control
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.pruning
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.original
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.retains
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.prefix
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.after_stem
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Active.not_hit
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Active.at_cut
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.one
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.finite_step
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.inside
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.drop
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.free
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.any_before
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.local_all
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.forced
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.earlier
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.trace
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.path_drop
#print axioms IU8111DC.TreeGame.Challenge.Fixed.seen_path
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.hit
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Control.hit_on_entry
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.data
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.exact_tree
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.same_nodes
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.pruned
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.stem
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.sub
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.fixed
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.readback
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.moves
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.free
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.opponent
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.active
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.forced
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.paths
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.hit
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Announcement.quasi
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Quasi.immediate
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Shared.agree
#print axioms IU8111DC.TreeGame.Challenge.Fixed.FixedOffer
#print axioms IU8111DC.TreeGame.Challenge.Fixed.FixedOffer.shared
#print axioms IU8111DC.TreeGame.Challenge.Fixed.FixedOffer.replies
#print axioms IU8111DC.TreeGame.Challenge.Fixed.FixedOffer.turn
#print axioms IU8111DC.TreeGame.Challenge.Fixed.FixedOffer.guarded
#print axioms IU8111DC.TreeGame.Challenge.Fixed.FixedOffer.reuse
#print axioms IU8111DC.TreeGame.Challenge.Fixed.Shared.fixed
#print axioms IU8111DC.TreeGame.Challenge.Fixed.FixedOffer.hit_matched
#print axioms IU8111DC.TreeGame.Challenge.fixed_at_ask
#print axioms IU8111DC.TreeGame.Challenge.fixed_announcement
#print axioms IU8111DC.TreeGame.Challenge.relative_fixed_announcement
