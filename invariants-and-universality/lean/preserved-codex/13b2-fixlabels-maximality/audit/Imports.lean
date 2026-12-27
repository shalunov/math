import StemSuccessor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.FixLabels
variable {V : ZFCModel.{0}}

#check Generic.truth
#check satisfaction
#check interpret_iff
#check Forces
#check IU11121.Forcing.monotone
#check Generic.directed
#check Generic.weaker
#check labels_total
#check check_eq
#check edge_valuation
#check successor
#check ground_copy
#check successor_ground_rosters
#check decoder_graph
#check meet_inputs
#check f_at
#check f_bit
#check V.laws.replacement
#check V.laws.union_spec
#check V.laws.power_spec
#check holds_entry
#check cover_bound
#check V.omega_ord
#check split_stock
#check stock_pair
#check V.relate
#check Roster.range_eq
#check Roster.pairs
#check Roster.unique
#print IU16410.FiniteSet
#print IU13B2.Dyadic.StemCode.Roster
#print IU13B2.Dyadic.StemCode.InternalAnti

end IU13B2.Dyadic.FixLabels

