import IU883GlobalLabel
open IU823FO IU882 IU883 IU883.Global
universe u
#check (IU883.Global.global_labeling_of_a_pair_8_8_3 :
    ∀ M : Model.{u}, AD M →
    ∃ (H : M.obj) (U V : Real M → Real M),
      BorelLabel M H U V ∧
      (∀ w, degree (U w) ≠ degree (V w)) ∧
      (∀ w z, degree w = degree z → Unordered (U w) (V w) (U z) (V z)) ∧
      NoSelector U V ∧ Construction U V)
#print IU883.Global.global_labeling_of_a_pair_8_8_3
#check IU883.Causal.prefix_transducer_and_docking
#check IU883.internal_obstruction_and_carrier_8_8_3
#print IU823FO.AD
#print IU883.Global.BorelLabel
#print IU883.Global.PairGraph
#print IU883.Global.OpenPre
#print IU883.Global.PackedGraph
#print IU883.Global.Code
#print IU883.Global.Header
#print IU883.Global.shape
#print IU883.Global.Form
#print IU883.Global.Eval
#check IU883.Global.Code.unique
#check IU883.Global.graph_read
#print IU883.Global.Unordered
#print IU883.Global.NoSelector
#print IU883.Global.Construction
#print IU883.Global.Rule
#print IU883.Global.SearchCodes
#print IU883.Global.LeastGraph
#print IU883.Global.first
#print IU883.Global.Candidate
#print IU883.Global.Valid
#print IU883.Global.Distinct
#print IU883.Global.leftRow
#print IU883.Global.rightRow
#print IU883.Global.chooseRow
#print IU883.Global.Run
#print IU883.Global.Out
#print IU883.Global.Test
#check IU883.Global.enumerates
#check IU883.Global.total_test
#check IU883.Global.Chart.le
#check IU883.Global.candidate_iff
#check IU883.Global.candidate_borel
#check IU883.Global.inverse_tail
#check IU883.Global.compare_range
#check IU883.Global.any_witness
#check IU883.Global.on_marked
#check IU883.Global.no_selector
