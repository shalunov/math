import IU622Cardinal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option pp.universes true

#check IU823FO.AD
#check IU622.Data
#check IU622F.zf
#check IU622F.maps_eq
#check IU622F.same_mem
#check IU622F.same_ord
#check IU622F.same_omega
#check IU622F.graph_code
#check IU622F.agree_bits
#check IU622F.registered
#check IU622F.mycielski
#check IU622F.split_generic
#check IU622F.code_choice
#check IU622F.table_choice
#check IU622F.category_case
#check IU622F.large_not_countable
#check IU622F.countable_KU
#check IU622F.four_unions
#check IU622F.common_omission
#check IU622F.joint_common_omission
#check IU622F.copy_perfect
#check IU622F.cantor_perfect
#check IU622F.same_restrictions
#check IU622F.cancel_graphs
#check IU622F.from_product
#check IU622F.cardinal_transfer
set_option pp.universes false

#print IU622F.Dense
#print IU622F.Generic
#print IU622F.Covers
#print IU622F.Small
#print IU622F.SmallSet
#print IU622F.CountableKU
#print IU622F.OrderedUnions
#print IU622F.Omission
#print IU622F.Miss
#print IU622F.Perfect
#print IU622F.ToProduct
#print IU622F.TagMap

#print axioms IU622F.zf
#print axioms IU622F.same_mem
#print axioms IU622F.same_ord
#print axioms IU622F.same_omega
#print axioms IU622F.maps_eq
#print axioms IU622F.graph_map
#print axioms IU622F.map_graph
#print axioms IU622F.binary
#print axioms IU622F.cantor_graph
#print axioms IU622F.cantor_ok
#print axioms IU622F.real_cantor
#print axioms IU622F.cantor_real
#print axioms IU622F.graph_code
#print axioms IU622F.agree_bits
#print axioms IU622F.least_spec
#print axioms IU622F.numLeast
#print axioms IU622F.cp_mono
#print axioms IU622F.cap_num
#print axioms IU622F.cap_s
#print axioms IU622F.cap_mono
#print axioms IU622F.tab_bound
#print axioms IU622F.extends_refl
#print axioms IU622F.extends_trans
#print axioms IU622F.task_mono
#print axioms IU622F.edit_inside
#print axioms IU622F.edit_at
#print axioms IU622F.meet_one
#print axioms IU622F.dGood
#print axioms IU622F.meet_all
#print axioms IU622F.numRefine
#print axioms IU622F.refined
#print axioms IU622F.registered
#print axioms IU622F.addr_s
#print axioms IU622F.addr_eq
#print axioms IU622F.val_binary
#print axioms IU622F.addr_bound
#print axioms IU622F.numSnoc
#print axioms IU622F.numWidth
#print axioms IU622F.numSeed
#print axioms IU622F.numGrow
#print axioms IU622F.numTree
#print axioms IU622F.numPath
#print axioms IU622F.growStep
#print axioms IU622F.tree_s
#print axioms IU622F.tree_refined
#print axioms IU622F.seed_addr
#print axioms IU622F.snoc_spec
#print axioms IU622F.path_grow
#print axioms IU622F.path_chain
#print axioms IU622F.branch_v
#print axioms IU622F.branch_read
#print axioms IU622F.split_bit
#print axioms IU622F.val_ext
#print axioms IU622F.branch_inj
#print axioms IU622F.branch_cont
#print axioms IU622F.image_copy
#print axioms IU622F.decode_v
#print axioms IU622F.decode_eq
#print axioms IU622F.uniform
#print axioms IU622F.source_v
#print axioms IU622F.position_num
#print axioms IU622F.position_down
#print axioms IU622F.separated
#print axioms IU622F.mycielski
#print axioms IU622F.split_generic
#print axioms IU622F.read_split
#print axioms IU622F.omission_of_code
#print axioms IU622F.determined
#print axioms IU622F.rvChooser
#print axioms IU622F.code_choice
#print axioms IU622F.map_d
#print axioms IU622F.rect_d
#print axioms IU622F.chart_pred
#print axioms IU622F.nat_pair_bound
#print axioms IU622F.table_choice
#print axioms IU622F.small_congr
#print axioms IU622F.ordered_step
#print axioms IU622F.four_unions
#print axioms IU622F.numAct
#print axioms IU622F.numBlank
#print axioms IU622F.act_i
#print axioms IU622F.blank_i
#print axioms IU622F.fits_pre
#print axioms IU622F.rect_back
#print axioms IU622F.fits_merge
#print axioms IU622F.rect_merge
#print axioms IU622F.play_step
#print axioms IU622F.play_s
#print axioms IU622F.numPlay
#print axioms IU622F.size_play
#print axioms IU622F.yields_unique
#print axioms IU622F.target_d
#print axioms IU622F.turn_form
#print axioms IU622F.numSide
#print axioms IU622F.numBefore
#print axioms IU622F.numTurn
#print axioms IU622F.response_d
#print axioms IU622F.signal_real
#print axioms IU622F.response_real
#print axioms IU622F.move_num
#print axioms IU622F.advStep
#print axioms IU622F.run_in
#print axioms IU622F.plays_point
#print axioms IU622F.blank_rect
#print axioms IU622F.category_case
#print axioms IU622F.box_spec
#print axioms IU622F.box_num
#print axioms IU622F.bundle_num
#print axioms IU622F.bundle_left
#print axioms IU622F.bundle_right
#print axioms IU622F.step_horiz
#print axioms IU622F.horiz_num
#print axioms IU622F.coord_chain
#print axioms IU622F.row_v
#print axioms IU622F.horizontal
#print axioms IU622F.inv_v
#print axioms IU622F.inv_spec
#print axioms IU622F.different
#print axioms IU622F.step_vertical
#print axioms IU622F.vertical_s
#print axioms IU622F.vertical_chain
#print axioms IU622F.vertical_witness
#print axioms IU622F.large_not_countable
#print axioms IU622F.countable_KU
#print axioms IU622F.common_omission
#print axioms IU622F.zip_codes
#print axioms IU622F.include_code
#print axioms IU622F.joint_common_omission
#print axioms IU622F.addr_agree
#print axioms IU622F.step_descend
#print axioms IU622F.live_child
#print axioms IU622F.numWalk
#print axioms IU622F.live_path
#print axioms IU622F.closed_image
#print axioms IU622F.neighbor
#print axioms IU622F.copy_perfect
#print axioms IU622F.cantor_perfect
#print axioms IU622F.same_restrictions
#print axioms IU622F.cancel_graphs
#print axioms IU622F.from_product
#print axioms IU622F.cardinal_transfer
