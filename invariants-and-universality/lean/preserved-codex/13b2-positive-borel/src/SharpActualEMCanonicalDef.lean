import SharpActualEMCanonicalAt
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A a U O : V.obj}

/-- A packed order history reads exactly the given level and order.
At a limit, coherence of ticket histories alone identifies ordered
pairs. The cap relation hypothesis excludes any non-pair residue. -/
theorem sharp_actual_em_canonical_at_iff (oa : V.Ordinal a) :
    (∃ J, relativeHistory V (sharpEMOrderStep V A) a J ∧
      ∃ Y, V.atPair J a Y ∧ sharpEMOrderState V Y U O) ↔
      sharpEMCanonicalAt V A a U O := by
  have aa : V.mem a (V.succ a) := (V.mem_succ _ _).mpr (.inr rfl)
  constructor
  · rintro ⟨J,jh,Y,jy,yo⟩
    obtain ⟨F,levels⟩ := sharp_actual_marked_history_base V A a oa
    obtain ⟨I,H,ih,ticket,states⟩ := sharp_actual_em_canonical_history_on oa levels
    have ij := relative_history_coherent (Step := sharpEMOrderStep V A) oa oa
      (fun _ _ _ => sharp_actual_em_order_step_unique) ih jh a aa aa
    obtain ⟨_,_,rfl,jm,_⟩ := jh
    have state := states _ aa
    rw [ij,map_at jm jy] at state
    obtain ⟨fu,ho⟩ := sharp_actual_em_order_state_unique state yo
    exact ⟨F,H,ticket,fu,ho,yo.2.1,fun _ _ _ _ => Iff.rfl⟩
  · rintro ⟨F,H,ticket,rfl,rfl,rel⟩
    obtain ⟨J,I,jh,other,states⟩ := sharp_actual_em_canonical_history_on oa ticket.levels
    have edges := (sharp_actual_em_ticket_history_coherent oa oa ticket other a aa aa).2
    have state := states _ aa
    have eq : V.app H a = V.app I a := by
      apply V.laws.ext
      intro z
      constructor
      · intro h
        obtain ⟨x,y,_,_,rfl⟩ := rel.1 _ h
        exact (edges x y).mp h
      · intro h
        obtain ⟨x,y,_,_,rfl⟩ := state.2.1 _ h
        exact (edges x y).mpr h
    refine ⟨J,jh,V.app J a,?_,eq.symm ▸ state⟩
    obtain ⟨_,_,rfl,jm,_⟩ := jh
    exact (jm.2 _ aa).2

theorem sharp_actual_em_canonical_at_def (V : ZFCModel.{0}) (A a U O : Nat) :
    V.D (fun s => V.Ordinal (s a) ∧ sharpEMCanonicalAt V (s A) (s a) (s U) (s O)) := by
  have d : V.D (fun s => V.Ordinal (s a) ∧
      ∃ J, relativeHistory V (sharpEMOrderStep V (s A)) (s a) J ∧
        ∃ Y, V.atPair J (s a) Y ∧ sharpEMOrderState V Y (s U) (s O)) := by
    apply D.both
    · unfold Sets.Ordinal Sets.isTrans
      int16410
    apply D.some
    apply D.both (relative_history_parameter_definable
      (sharp_actual_em_order_step_def (sharp_em_successor_def V)) (A+1) (a+1) 0)
    apply D.some
    exact (D.atPair V 1 (a+2) 0).both (sharp_actual_em_order_state_def V 0 (U+2) (O+2))
  exact d.congr fun _ => and_congr_right sharp_actual_em_canonical_at_iff

end IU13B2.Dyadic.InternalTree.Loom
