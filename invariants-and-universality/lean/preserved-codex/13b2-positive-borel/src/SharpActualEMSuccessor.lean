import SharpActualEMTicketHistories
import SharpActualEMTicketBank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U R W S W' S' : V.obj}

def sharpEMSuccessor (V : ZFCModel.{0}) (A U R W S : V.obj) : Prop :=
  ∃ B Eval P K Q, SharpEMLiteralTicketBank V U A W R B Eval P ∧
    SharpEMTicketStep V U W R B Eval P K Q S

theorem sharp_actual_em_successor_unique (h : sharpEMSuccessor V A U R W S)
    (k : sharpEMSuccessor V A U R W' S') : W = W' ∧ S = S' := by
  obtain ⟨_,_,_,_,_,b,s⟩ := h
  obtain ⟨_,_,_,_,_,b',s'⟩ := k
  obtain ⟨_,e,_,_,_,_,r⟩ := sharp_actual_em_ticket_successor_coherent b s b' s' (fun _ _ _ _ => Iff.rfl)
  exact ⟨e,r⟩

theorem sharp_actual_em_successor_exists (tr : V.isTrans U) (wo : SharpActualSetWellorder V U R)
    (d : sharpLiteralMarkedDef V A U W) :
    ∃ S, sharpEMSuccessor V A U R W S ∧ SharpActualSetWellorder V W S ∧ V.Rel W W S (V.atPair S) := by
  obtain ⟨_,B,E,P,K,Q,S,_,bank,step,_⟩ := sharp_actual_em_literal_bank_extension tr wo d
  exact ⟨S,⟨B,E,P,K,Q,bank,step⟩,step.order,step.final.1,fun _ _ _ _ => Iff.rfl⟩
end IU13B2.Dyadic.InternalTree.Loom
