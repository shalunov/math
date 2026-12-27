import IU891RandomExclusion

/-! Named signatures and transitive axiom reports for the scoped results. -/
set_option autoImplicit false
set_option pp.proofs false

#check @IU891.Timed.RandomBank.GoodRows
#print axioms IU891.Timed.RandomBank.GoodRows
#check @IU891.Timed.RandomBank.rowsD
#print axioms IU891.Timed.RandomBank.rowsD
#check @IU891.Timed.RandomBank.rows_exist
#print axioms IU891.Timed.RandomBank.rows_exist
#check @IU891.Timed.RandomBank.good_up
#print axioms IU891.Timed.RandomBank.good_up
#check @IU891.Timed.RandomBank.cover_up
#print axioms IU891.Timed.RandomBank.cover_up
#check @IU891.Timed.RandomBank.named_cover
#print axioms IU891.Timed.RandomBank.named_cover
#check @IU891.Timed.RandomBank.choose_hulls
#print axioms IU891.Timed.RandomBank.choose_hulls
#check @IU891.Ordered.not_RandomInCategory
#print axioms IU891.Ordered.not_RandomInCategory
#check @IU891.Timed.RandomBank.Reads
#print axioms IU891.Timed.RandomBank.Reads
#check @IU891.Timed.RandomBank.readsD
#print axioms IU891.Timed.RandomBank.readsD
#check @IU891.Timed.RandomBank.Reads.unique
#print axioms IU891.Timed.RandomBank.Reads.unique
#check @IU891.Timed.RandomBank.name_exhaustion
#print axioms IU891.Timed.RandomBank.name_exhaustion
#check @IU891.Timed.RandomBank.outside_small
#print axioms IU891.Timed.RandomBank.outside_small
#check @IU891.Timed.RandomBank.next_node
#print axioms IU891.Timed.RandomBank.next_node
#check @IU891.Timed.RandomBank.leaf
#print axioms IU891.Timed.RandomBank.leaf
#check @IU891.Timed.RandomBank.good_graph
#print axioms IU891.Timed.RandomBank.good_graph
#check @IU891.Timed.RandomBank.common_cover
#print axioms IU891.Timed.RandomBank.common_cover

set_option pp.explicit true in
set_option pp.universes true in
#check @IU891.Ordered.not_RandomInCategory
