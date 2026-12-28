import ZFCSyntax1634
import ConstructibleGCH16410
import SkolemTransfer16410

/-! A countable, possibly externally ill-founded internal GCH model
from finitary tableau consistency. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace IU1634.Syntax
open IU16410 IU16410.Hull

def gchCode : Code (fun N _ => N.GCH) := by
  unfold Sets.GCH Sets.Next Sets.InfiniteCard Sets.Card Sets.Ordinal Sets.isTrans Sets.sub
    Sets.Equinum Sets.Map Sets.InjOn Sets.Onto Sets.atPair Sets.ordered Sets.singleton
  quote1634

theorem gch_syntactic (h : Con zfc) : Con (withSentence gchCode.test) :=
  (con_sentence gchCode).mpr (conZFC_to_consistent_gch (con_zfc.mp h))

theorem proof_ground (h : Con zfc) :
    ∃ M : ZFCModel.{0}, CountableModel M ∧ M.GCH := by
  obtain ⟨M,g⟩ := conZFC_to_consistent_gch (con_zfc.mp h)
  exact ⟨Hull.model M,Hull.small M,Hull.gch g⟩

end IU1634.Syntax
