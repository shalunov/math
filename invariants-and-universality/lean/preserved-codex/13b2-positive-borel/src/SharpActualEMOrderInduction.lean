import SharpActualEMOrderRecursion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A a F H J X Y Z : V.obj}

/-- Induct on the coded predicate of state and wellorder validity.
The literal ticket bank is only used in the induction step. -/
theorem sharp_actual_em_order_induction
    (oa : V.Ordinal a) (levels : relativeHistory V (sharpMarkedDefBase V A) a F)
    (jm : V.Map J (V.succ a) X) (hm : V.Map H (V.succ a) Y)
    (advance : ∀ n, V.mem n (V.succ a) →
      (∀ j, V.mem j n → sharpEMOrderState V (V.app J j) (V.app F j) (V.app H j) ∧
        SharpActualSetWellorder V (V.app F j) (V.app H j)) →
      sharpEMOrderState V (V.app J n) (V.app F n) (V.app H n) ∧ sharpEMOrderEquation V A F H n) :
    SharpEMTicketHistory V A a F H ∧
      ∀ i, V.mem i (V.succ a) → sharpEMOrderState V (V.app J i) (V.app F i) (V.app H i) := by
  have copy := levels
  obtain ⟨_,_,rfl,fm,_⟩ := copy
  obtain ⟨B,r⟩ := V.cut (V.succ a) (push J (push F (V.env H)))
    (fun s => ∃ z u h, V.atPair (s 1) (s 0) z ∧ V.atPair (s 2) (s 0) u ∧ V.atPair (s 3) (s 0) h ∧
      ¬ (sharpEMOrderState V z u h ∧ SharpActualSetWellorder V u h)) (by
        repeat first
          | apply sharp_actual_em_order_state_def
          | apply sharp_actual_em_order_def
          | apply D.atPair
          | apply D.some
          | apply D.both
          | apply D.neg)
  change ∀ i, V.mem i B ↔ V.mem i (V.succ a) ∧ ∃ z u h,
    V.atPair J i z ∧ V.atPair F i u ∧ V.atPair H i h ∧
      ¬ (sharpEMOrderState V z u h ∧ SharpActualSetWellorder V u h) at r
  let valid (i : V.obj) := sharpEMOrderState V (V.app J i) (V.app F i) (V.app H i) ∧
    SharpActualSetWellorder V (V.app F i) (V.app H i)
  have sa := sharp_em_succ_ordinal oa
  have bad (i : V.obj) (hi : V.mem i (V.succ a)) (no : ¬ valid i) : V.mem i B :=
    (r _).mpr ⟨hi,_,_,_,(jm.2 _ hi).2,(fm.2 _ hi).2,(hm.2 _ hi).2,no⟩
  have all (i : V.obj) (hi : V.mem i (V.succ a)) : valid i := by
    apply Classical.byContradiction
    intro no
    obtain ⟨n,nb,min⟩ := V.laws.foundation B (nonempty_set (bad i hi no))
    obtain ⟨na,z,u,h,jn,fn',hn,fail⟩ := (r _).mp nb
    rw [← map_at jm jn,← map_at fm fn',← map_at hm hn] at fail
    have past (j : V.obj) (jn : V.mem j n) : valid j :=
      Classical.byContradiction fun no => min _ jn (bad _ (sa.1 _ na _ jn) no)
    apply fail
    refine ⟨(advance n na past).1,sharp_actual_em_ticket_segment_order oa na levels hm ?_⟩
    intro j js
    rcases (V.mem_succ _ _).mp js with jn|rfl
    · exact (advance _ (sa.1 _ na _ jn)
        (fun k kj => past _ ((ord_mem sa na).1 _ jn _ kj))).2
    · exact (advance _ na past).2
  exact ⟨sharp_actual_em_ticket_equations levels hm (fun _ hi =>
    (advance _ hi (fun _ ji => all _ (sa.1 _ hi _ ji))).2),fun _ hi => (all _ hi).1⟩
end IU13B2.Dyadic.InternalTree.Loom
