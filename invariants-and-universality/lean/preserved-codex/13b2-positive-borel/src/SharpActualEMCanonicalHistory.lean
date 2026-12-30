import SharpActualEMOrderInduction
import SharpActualEMOrderUnion
import SharpActualEMTicketSuccessorDef
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A a F H J X Y Z : V.obj}

private theorem atLimit {Op : V.obj → V.obj → Prop} {n : V.obj}
    (oa : V.Ordinal a) (na : V.mem n (V.succ a)) (m : V.Map F (V.succ a) X)
    (rule : relativeHistoryRule V Op n F (V.app F n))
    (lim : ¬ ∃ j, V.mem j n ∧ n = V.succ j) (z : V.obj) :
    V.mem z (V.app F n) ↔ ∃ j, V.mem j n ∧ V.mem z (V.app F j) := by
  rw [rule.2 lim]
  exact ⟨fun ⟨j,_,jn,e,h⟩ => ⟨j,jn,(map_at m e).symm ▸ h⟩,fun ⟨j,jn,h⟩ =>
    ⟨j,_,jn,(m.2 _ ((sharp_em_succ_ordinal oa).1 _ na _ jn)).2,h⟩⟩

/-- The totalized recursion follows the genuine R3 rules at every
stage of the supplied marked history. No choice of tie order enters. -/
theorem sharp_actual_em_canonical_history_on (oa : V.Ordinal a)
    (levels : relativeHistory V (sharpMarkedDefBase V A) a F) :
    ∃ J H, relativeHistory V (sharpEMOrderStep V A) a J ∧ SharpEMTicketHistory V A a F H ∧
      ∀ i, V.mem i (V.succ a) → sharpEMOrderState V (V.app J i) (V.app F i) (V.app H i) := by
  obtain ⟨J,jh⟩ := sharp_actual_em_order_recursion A (sharp_em_successor_def V) oa
  have copy := jh
  obtain ⟨_,_,rfl,jm,jrule⟩ := copy
  obtain ⟨K,H,_,_,_,hm,read⟩ := sharp_actual_em_order_read_extract jm
  refine ⟨J,H,jh,sharp_actual_em_order_induction oa levels jm hm ?_⟩
  have stages := sharp_actual_em_history_stages oa levels
  obtain ⟨_,_,rfl,fm,frule⟩ := levels
  intro n na past
  have rf := frule _ _ (fm.2 _ na).2
  have rj := jrule _ _ (jm.2 _ na).2
  have after (j : V.obj) (jn : V.mem j n) (e : n = V.succ j) :=
    let ja := (sharp_em_succ_ordinal oa).1 _ na _ jn
    sharp_actual_em_order_step_read (past _ jn).1 (stages j ja _ (fm.2 _ ja).2).1 (past _ jn).2
      (rf.1 _ _ jn e (fm.2 _ ja).2) (rj.1 _ _ jn e (jm.2 _ ja).2) (read n na)
  by_cases sn : ∃ j, V.mem j n ∧ n = V.succ j
  · obtain ⟨j,jn,e⟩ := sn
    exact ⟨(after _ jn e).1,(fun _ h q => (after _ h q).2),fun no => (no ⟨j,jn,e⟩).elim⟩
  · obtain ⟨state,carrier,edge⟩ := sharp_actual_em_order_state_union (read _ na)
      (fun j jn => (past j jn).1) (atLimit oa na jm rj sn)
    have eq : V.app K n = V.app F n :=
      V.laws.ext _ _ fun x => (carrier x).trans (atLimit oa na fm rf sn x).symm
    exact ⟨eq ▸ state,(fun j jn e => (sn ⟨j,jn,e⟩).elim),fun _ => edge⟩

theorem sharp_actual_em_canonical_history (A : V.obj) (oa : V.Ordinal a) :
    ∃ F H, SharpEMTicketHistory V A a F H ∧
      SharpActualSetWellorder V (V.app F a) (V.app H a) ∧
      ∀ b G I, V.Ordinal b → SharpEMTicketHistory V A b G I →
        ∀ i, V.mem i (V.succ a) → V.mem i (V.succ b) →
          V.app F i = V.app G i ∧
          (∀ x y, V.atPair (V.app H i) x y ↔ V.atPair (V.app I i) x y) := by
  obtain ⟨F,levels⟩ := sharp_actual_marked_history_base V A a oa
  obtain ⟨_,H,_,ticket,_⟩ := sharp_actual_em_canonical_history_on oa levels
  exact ⟨F,H,ticket,sharp_actual_em_ticket_history_wellorder oa ticket a
    ((V.mem_succ _ _).mpr (.inr rfl)),fun _ _ _ ob other =>
    sharp_actual_em_ticket_history_coherent oa ob ticket other⟩

end IU13B2.Dyadic.InternalTree.Loom
