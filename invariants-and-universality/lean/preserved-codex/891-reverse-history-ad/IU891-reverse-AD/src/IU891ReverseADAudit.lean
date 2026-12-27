import IU891ReverseAD

/-! Signatures and transitive axiom reports for the internal AD transport. -/
set_option autoImplicit false
set_option pp.proofs false

#check @IU891.ReverseAD.op_eq
#print axioms IU891.ReverseAD.op_eq
#check @IU891.ReverseAD.edge_mem
#print axioms IU891.ReverseAD.edge_mem
#check @IU891.ReverseAD.read_edge
#print axioms IU891.ReverseAD.read_edge
#check @IU891.ReverseAD.graph_of_play
#print axioms IU891.ReverseAD.graph_of_play
#check @IU891.ReverseAD.seg_of_map
#print axioms IU891.ReverseAD.seg_of_map
#check @IU891.ReverseAD.map_of_seg
#print axioms IU891.ReverseAD.map_of_seg
#check @IU891.ReverseAD.history_iff
#print axioms IU891.ReverseAD.history_iff
#check @IU891.ReverseAD.seg_sub
#print axioms IU891.ReverseAD.seg_sub
#check @IU891.ReverseAD.read_past_end
#print axioms IU891.ReverseAD.read_past_end
#check @IU891.ReverseAD.left
#print axioms IU891.ReverseAD.left
#check @IU891.ReverseAD.right
#print axioms IU891.ReverseAD.right
#check @IU891.ReverseAD.inside_left
#print axioms IU891.ReverseAD.inside_left
#check @IU891.ReverseAD.inside_right
#print axioms IU891.ReverseAD.inside_right
#check @IU891.ReverseAD.odd_ne_even
#print axioms IU891.ReverseAD.odd_ne_even
#check @IU891.ReverseAD.even_turn
#print axioms IU891.ReverseAD.even_turn
#check @IU891.ReverseAD.odd_turn
#print axioms IU891.ReverseAD.odd_turn
#check @IU891.ReverseAD.boards
#print axioms IU891.ReverseAD.boards
#check @IU891.ReverseAD.pair_mem
#print axioms IU891.ReverseAD.pair_mem
#check @IU891.ReverseAD.board_of_graph
#print axioms IU891.ReverseAD.board_of_graph
#check @IU891.ReverseAD.board_of_seg
#print axioms IU891.ReverseAD.board_of_seg
#check @IU891.ReverseAD.left_fn
#print axioms IU891.ReverseAD.left_fn
#check @IU891.ReverseAD.right_fn
#print axioms IU891.ReverseAD.right_fn
#check @IU891.ReverseAD.segment_def
#print axioms IU891.ReverseAD.segment_def
#check @IU891.ReverseAD.stamp
#print axioms IU891.ReverseAD.stamp
#check @IU891.ReverseAD.stamp_def
#print axioms IU891.ReverseAD.stamp_def
#check @IU891.ReverseAD.empty_stamp
#print axioms IU891.ReverseAD.empty_stamp
#check @IU891.ReverseAD.row
#print axioms IU891.ReverseAD.row
#check @IU891.ReverseAD.make_strategy
#print axioms IU891.ReverseAD.make_strategy
#check @IU891.ReverseAD.reinterleave
#print axioms IU891.ReverseAD.reinterleave
#check @IU891.ReverseAD.split_play
#print axioms IU891.ReverseAD.split_play
#check @IU891.ReverseAD.wins_pair
#print axioms IU891.ReverseAD.wins_pair
#check @IU891.ReverseAD.pair_event
#print axioms IU891.ReverseAD.pair_event
#check @IU891.ReverseAD.pair_typed
#print axioms IU891.ReverseAD.pair_typed
#check @IU891.ReverseAD.pair_mem_iff
#print axioms IU891.ReverseAD.pair_mem_iff
#check @IU891.ReverseAD.payoff_iff
#print axioms IU891.ReverseAD.payoff_iff
#check @IU891.ReverseAD.paired_play_iff
#print axioms IU891.ReverseAD.paired_play_iff
#check @IU891.ReverseAD.moment_round
#print axioms IU891.ReverseAD.moment_round
#check @IU891.ReverseAD.moment_turn
#print axioms IU891.ReverseAD.moment_turn
#check @IU891.ReverseAD.stamp_eq
#print axioms IU891.ReverseAD.stamp_eq
#check @IU891.ReverseAD.key_iff
#print axioms IU891.ReverseAD.key_iff
#check @IU891.ReverseAD.reply
#print axioms IU891.ReverseAD.reply
#check @IU891.ReverseAD.reply_at
#print axioms IU891.ReverseAD.reply_at
#check @IU891.ReverseAD.reply_unused
#print axioms IU891.ReverseAD.reply_unused
#check @IU891.ReverseAD.reply_def
#print axioms IU891.ReverseAD.reply_def
#check @IU891.ReverseAD.strategy_of_native
#print axioms IU891.ReverseAD.strategy_of_native
#check @IU891.ReverseAD.obey
#print axioms IU891.ReverseAD.obey
#check @IU891.ReverseAD.transport_win
#print axioms IU891.ReverseAD.transport_win
#check @IU891.ReverseAD.history_ad
#print axioms IU891.ReverseAD.history_ad

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.ReverseAD.history_ad
