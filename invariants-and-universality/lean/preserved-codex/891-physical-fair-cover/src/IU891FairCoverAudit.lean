import IU891FairCover

/-! Signatures and transitive axiom reports for the fair-cover translation. -/
set_option autoImplicit false
set_option pp.proofs false

#check @IU891.Cover.edge_mem
#print axioms IU891.Cover.edge_mem
#check @IU891.Cover.pair_mem
#print axioms IU891.Cover.pair_mem
#check @IU891.Cover.idx_sub
#print axioms IU891.Cover.idx_sub
#check @IU891.Cover.norm_v
#print axioms IU891.Cover.norm_v
#check @IU891.Cover.addr
#print axioms IU891.Cover.addr
#check @IU891.Cover.addr_mem
#print axioms IU891.Cover.addr_mem
#check @IU891.Cover.addr_edge
#print axioms IU891.Cover.addr_edge
#check @IU891.Cover.addr_injection
#print axioms IU891.Cover.addr_injection
#check @IU891.Cover.physicalRows
#print axioms IU891.Cover.physicalRows
#check @IU891.Cover.physical_mem
#print axioms IU891.Cover.physical_mem
#check @IU891.Cover.physical_sub
#print axioms IU891.Cover.physical_sub
#check @IU891.Cover.physical_pull
#print axioms IU891.Cover.physical_pull
#check @IU891.Cover.physical_bit
#print axioms IU891.Cover.physical_bit
#check @IU891.Cover.physical_row
#print axioms IU891.Cover.physical_row
#check @IU891.Cover.physical_row_iff
#print axioms IU891.Cover.physical_row_iff
#check @IU891.Cover.physical_empty
#print axioms IU891.Cover.physical_empty
#check @IU891.Cover.le_sub
#print axioms IU891.Cover.le_sub
#check @IU891.Cover.shift
#print axioms IU891.Cover.shift
#check @IU891.Cover.shift_mem
#print axioms IU891.Cover.shift_mem
#check @IU891.Cover.shift_edge
#print axioms IU891.Cover.shift_edge
#check @IU891.Cover.shift_inj
#print axioms IU891.Cover.shift_inj
#check @IU891.Cover.shift_image
#print axioms IU891.Cover.shift_image
#check @IU891.Cover.exchange
#print axioms IU891.Cover.exchange
#check @IU891.Cover.word_split
#print axioms IU891.Cover.word_split
#check @IU891.Cover.shorten
#print axioms IU891.Cover.shorten
#check @IU891.Cover.bijective_on_image
#print axioms IU891.Cover.bijective_on_image
#check @IU891.Cover.Lifted
#print axioms IU891.Cover.Lifted
#check @IU891.Cover.lift_exists
#print axioms IU891.Cover.lift_exists
#check @IU891.Cover.cap_sub
#print axioms IU891.Cover.cap_sub
#check @IU891.Cover.lift_open
#print axioms IU891.Cover.lift_open
#check @IU891.Cover.cap_pull
#print axioms IU891.Cover.cap_pull
#check @IU891.Cover.image_cover
#print axioms IU891.Cover.image_cover
#check @IU891.Cover.fill
#print axioms IU891.Cover.fill
#check @IU891.Cover.trace_bound
#print axioms IU891.Cover.trace_bound
#check @IU891.Cover.level_cost
#print axioms IU891.Cover.level_cost
#check @IU891.Cover.tags
#print axioms IU891.Cover.tags
#check @IU891.Cover.hits
#print axioms IU891.Cover.hits
#check @IU891.Cover.seen_iff
#print axioms IU891.Cover.seen_iff
#check @IU891.Cover.seen_set
#print axioms IU891.Cover.seen_set
#check @IU891.Cover.reads
#print axioms IU891.Cover.reads
#check @IU891.Cover.read_embedding
#print axioms IU891.Cover.read_embedding
#check @IU891.Cover.denominator
#print axioms IU891.Cover.denominator
#check @IU891.Cover.native_budget
#print axioms IU891.Cover.native_budget
#check @IU891.Cover.fairAE_to_native
#print axioms IU891.Cover.fairAE_to_native

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Cover.fairAE_to_native
