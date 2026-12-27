import O8111Client

#check IU8111DC.open_board_determined
#check IU8111DC.isOpen_board_determined
#check IU8111DC.open_hit_iff
#check IU8111DC.relative_open_family
#check IU8111DC.relative_open_boards
#check IU8111DC.transfer_open
#check IU8111DC.Reach.positions
#check IU8111DC.Reach.all_moves
#check IU8111DC.Reach.left_iff
#check IU8111DC.Reach.right_iff
#check IU8111DC.Reach.play_first
#check IU8111DC.Reach.play_second
#check IU8111DC.Reach.recursion
#check IU8111DC.Reach.recurs_unique
#check IU8111DC.Reach.zero_stage
#check IU8111DC.Reach.successor
#check IU8111DC.Reach.limit_stage
#check IU8111DC.Reach.rank_spec
#check IU8111DC.Reach.rank_graph
#check IU8111DC.Reach.bound_exists
#check IU8111DC.Reach.stable
#check IU8111DC.Reach.attractor
#check IU8111DC.Reach.force_lower
#check IU8111DC.Reach.opener_least
#check IU8111DC.Reach.opener_default
#check IU8111DC.Reach.blocker_least
#check IU8111DC.Reach.blocker_default
#check IU8111DC.Reach.opener_in
#check IU8111DC.Reach.blocker_in
#check IU8111DC.Reach.no_descent
#check IU8111DC.Reach.eventually_hit
#check IU8111DC.Reach.never_hit
#check IU8111DC.Reach.open_wins
#check IU8111DC.Reach.avoid_wins

#print IU8111DC.OpenHit
#print IU8111DC.Reach.key
#print IU8111DC.Reach.left
#print IU8111DC.Reach.right
#print IU8111DC.Reach.advance
#print IU8111DC.Reach.Valid
#print IU8111DC.Reach.Hit
#print IU8111DC.Reach.Force
#print IU8111DC.Reach.Post
#print IU8111DC.Reach.Stage
#print IU8111DC.Reach.Recurs
#print IU8111DC.Reach.Earliest
#print IU8111DC.Reach.rank
#print IU8111DC.Reach.Drop
#print IU8111DC.Reach.Stay
#print IU8111DC.Reach.opener
#print IU8111DC.Reach.blocker

#print axioms IU8111DC.OpenHit
#print axioms IU8111DC.Reach.front
#print axioms IU8111DC.Reach.length_front
#print axioms IU8111DC.Reach.addr_wins
#print axioms IU8111DC.Reach.cellFront
#print axioms IU8111DC.Reach.goodWord
#print axioms IU8111DC.Reach.goodWordD
#print axioms IU8111DC.Reach.good_iff
#print axioms IU8111DC.open_hit_iff
#print axioms IU8111DC.Reach.key
#print axioms IU8111DC.Reach.left
#print axioms IU8111DC.Reach.right
#print axioms IU8111DC.Reach.root
#print axioms IU8111DC.Reach.initial
#print axioms IU8111DC.Reach.key_iff
#print axioms IU8111DC.Reach.left_iff
#print axioms IU8111DC.Reach.right_iff
#print axioms IU8111DC.Reach.distinct
#print axioms IU8111DC.Reach.advance
#print axioms IU8111DC.Reach.advanceD
#print axioms IU8111DC.Reach.play_first
#print axioms IU8111DC.Reach.play_second
#print axioms IU8111DC.Reach.leftD
#print axioms IU8111DC.Reach.rightD
#print axioms IU8111DC.Reach.Valid
#print axioms IU8111DC.Reach.validD
#print axioms IU8111DC.Reach.reset_move
#print axioms IU8111DC.Reach.all_moves
#print axioms IU8111DC.Reach.Hit
#print axioms IU8111DC.Reach.hitD
#print axioms IU8111DC.Reach.hit_left
#print axioms IU8111DC.Reach.no_right
#print axioms IU8111DC.Reach.hit_valid
#print axioms IU8111DC.Reach.positions
#print axioms IU8111DC.Reach.Force
#print axioms IU8111DC.Reach.force_mono
#print axioms IU8111DC.Reach.Cell
#print axioms IU8111DC.Reach.Post
#print axioms IU8111DC.Reach.Stage
#print axioms IU8111DC.Reach.cellD
#print axioms IU8111DC.Reach.forcedD
#print axioms IU8111DC.Reach.postD
#print axioms IU8111DC.Reach.stageD
#print axioms IU8111DC.Reach.unfold_stage
#print axioms IU8111DC.Reach.TableAt
#print axioms IU8111DC.Reach.table_exists
#print axioms IU8111DC.Reach.TableAt.readback
#print axioms IU8111DC.Reach.stage_eq
#print axioms IU8111DC.Reach.below
#print axioms IU8111DC.Reach.succ_mem
#print axioms IU8111DC.Reach.succ_ord
#print axioms IU8111DC.Reach.zero_ord
#print axioms IU8111DC.Reach.stage_mono
#print axioms IU8111DC.Reach.zero_stage
#print axioms IU8111DC.Reach.successor
#print axioms IU8111DC.Reach.limit_stage
#print axioms IU8111DC.Reach.Recurs
#print axioms IU8111DC.Reach.recursion
#print axioms IU8111DC.Reach.recurs_unique
#print axioms IU8111DC.Reach.subD
#print axioms IU8111DC.Reach.transitiveD
#print axioms IU8111DC.Reach.ordinalD
#print axioms IU8111DC.Reach.Won
#print axioms IU8111DC.Reach.Earliest
#print axioms IU8111DC.Reach.rank
#print axioms IU8111DC.Reach.wonD
#print axioms IU8111DC.Reach.earliestD
#print axioms IU8111DC.Reach.rankD
#print axioms IU8111DC.Reach.cmp
#print axioms IU8111DC.Reach.rank_spec
#print axioms IU8111DC.Reach.outside_rank
#print axioms IU8111DC.Reach.rank_ordinal
#print axioms IU8111DC.Reach.rank_below
#print axioms IU8111DC.Reach.rank_graph
#print axioms IU8111DC.Reach.bound_exists
#print axioms IU8111DC.Reach.reached
#print axioms IU8111DC.Reach.stable
#print axioms IU8111DC.Reach.closed
#print axioms IU8111DC.Reach.goal
#print axioms IU8111DC.Reach.Lower
#print axioms IU8111DC.Reach.force_lower
#print axioms IU8111DC.Reach.attractor
#print axioms IU8111DC.Reach.Data
#print axioms IU8111DC.Reach.Data.exact
#print axioms IU8111DC.Reach.Data.region
#print axioms IU8111DC.Reach.Data.value
#print axioms IU8111DC.Reach.data_exists
#print axioms IU8111DC.Reach.Drop
#print axioms IU8111DC.Reach.Stay
#print axioms IU8111DC.Reach.dropD
#print axioms IU8111DC.Reach.stayD
#print axioms IU8111DC.Reach.opener
#print axioms IU8111DC.Reach.blocker
#print axioms IU8111DC.Reach.opener_in
#print axioms IU8111DC.Reach.blocker_in
#print axioms IU8111DC.Reach.default_zero
#print axioms IU8111DC.Reach.opener_default
#print axioms IU8111DC.Reach.blocker_default
#print axioms IU8111DC.Reach.opener_least
#print axioms IU8111DC.Reach.stay_out
#print axioms IU8111DC.Reach.blocker_least
#print axioms IU8111DC.Reach.fixed_left
#print axioms IU8111DC.Reach.no_descent
#print axioms IU8111DC.Reach.first_drop
#print axioms IU8111DC.Reach.second_drop
#print axioms IU8111DC.Reach.fall
#print axioms IU8111DC.Reach.eventually_hit
#print axioms IU8111DC.Reach.never_hit
#print axioms IU8111DC.Reach.open_wins
#print axioms IU8111DC.Reach.avoid_wins
#print axioms IU8111DC.open_board_determined
#print axioms IU8111DC.isOpen_board_determined
#print axioms IU8111DC.transfer_open
#print axioms IU8111DC.relative_open_family
#print axioms IU8111DC.relative_open_boards
