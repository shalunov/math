import IU1077BankPairing
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence.Sewing
#print Pattern.Tie
#print Pattern.vertices
#print Pattern.Block
#print Raw.Join
#check @Pattern.BankStep.reverses
#check @Pattern.Walk.reverse
#check @Pattern.Walk.chain
#check @Pattern.Block.walk
#check @Pattern.index_turn
#check @Pattern.offset_next
#check @Pattern.in_block
#check @Pattern.bank_some
#check @Pattern.site_read
#check @Raw.Compatible
#check @Raw.descend
#check @Raw.joined
#check @Raw.joined_rev
#check @Raw.represent
#check @Pattern.ordered_pairing
