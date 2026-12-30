import IU13BNativeGStarOriginalIILocal
import IU13BNativeRule5PacketWitness

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

/-- Existing original node table read through the actual candidate
token's payload, not replaced by truth in an unrelated selected type. -/
def ActualPayloadNode (M : ZFCModel.{0}) (Payload Marks u s t : M.obj) : Prop :=
  ∃ c, M.atPair Marks (M.ordered s t) c ∧ M.mem c (M.app Payload u)

theorem actual_same_bank_node_iff
    {b : GStarAtoms M} {Requests Codes Payload Marks Lang I S g Bank u j s t : M.obj}
    (registry : ∀ v σ τ, b.node v σ τ ↔ ActualPayloadNode M Payload Marks v σ τ)
    (markMap : M.Map Marks Requests Codes)
    (request : M.mem (M.ordered s t) Requests)
    (jI : M.mem j I)
    (chosen : M.app Payload u = M.app Bank j)
    (truth : ∀ k, M.mem k I → typeTruth M (M.app Lang k) S g (M.app Bank k))
    (registered : M.mem (M.app Marks (M.ordered s t)) (M.app Lang j)) :
    b.node u s t ↔ M.mem (M.ordered (M.app Marks (M.ordered s t)) g) S := by
  rw [registry]
  unfold ActualPayloadNode
  rw [chosen]
  exact gstar_mark_reads markMap (truth _ jI) request registered

/-- Actual scoped satisfaction of the literal registered node
assertion is the checked node field of the original move, while the
row's authenticity and registered syntax are kept transparent. -/
theorem actual_same_bank_node_from_scoped_truth
    {b : GStarAtoms M} {Requests Codes Payload Marks Lang I S g Bank u s t v k Tree : M.obj}
    (registry : ∀ token σ τ, b.node token σ τ ↔ ActualPayloadNode M Payload Marks token σ τ)
    (markMap : M.Map Marks Requests Codes)
    (request : M.mem (M.ordered s t) Requests)
    (selected : ∃ j, M.mem j I ∧ M.app Payload u = M.app Bank j ∧
      M.mem (M.app Marks (M.ordered s t)) (M.app Lang j))
    (truth : ∀ k, M.mem k I → typeTruth M (M.app Lang k) S g (M.app Bank k))
    (codeRead : M.mem (M.ordered (M.app Marks (M.ordered s t)) g) S ↔ M.mem (M.ordered v (M.ordered k t)) Tree)
    (actualNode : M.mem (M.ordered v (M.ordered k t)) Tree) :
    b.node u s t := by
  obtain ⟨j,jI,row,registered⟩ := selected
  exact (actual_same_bank_node_iff registry markMap request jI row truth registered).mpr
    (codeRead.mpr actualNode)

end IU13B1.NativeGstar
