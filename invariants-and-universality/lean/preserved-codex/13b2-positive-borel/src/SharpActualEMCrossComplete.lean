import SharpActualEMCrossRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A U W C D E F S T R B : V.obj}

/-- Retain the entire internal prefix and record the value of every
remaining slot in the new assignment. -/
private theorem emCrossTrim {a x n : V.obj}
    (am : V.Map a V.omega U) (xu : V.mem x U) (nw : V.mem n V.omega) :
    ∃ b, V.Map b V.omega U ∧ (∀ h, V.mem h n → V.app a h = V.app b h) ∧
      ∀ h, V.mem h V.omega → ¬ V.mem h n → V.app b h = x := by
  obtain ⟨r,rel⟩ := V.relate V.omega U (push n (push a (V.env x)))
    (fun s => (V.mem (s 0) (s 2) → V.atPair (s 3) (s 0) (s 1)) ∧
      (¬ V.mem (s 0) (s 2) → s 1 = s 4)) (by int16410)
  change V.Rel V.omega U r (fun h z => (V.mem h n → V.atPair a h z) ∧
    (¬ V.mem h n → z = x)) at rel
  obtain ⟨b,bm,read⟩ := select rel (fun h hw => by
    by_cases hn : V.mem h n
    · exact ⟨_,(am.2 _ hw).1,fun _ => (am.2 _ hw).2,fun no => (no hn).elim⟩
    · exact ⟨x,xu,fun hit => (hn hit).elim,fun _ => rfl⟩)
  exact ⟨b,bm,fun h hn => map_at am ((read h (V.omega_ord.1 _ nw _ hn)).1 hn),
    fun h hw => (read h hw).2⟩

/-- Both frames use the same reading bound for each literal code.
After that bound, the old pair fills all remaining coordinates. -/
theorem sharp_actual_em_cross_complete (G : SharpEMDecoder V)
    (f : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W D F T)
    (old : ∃ x y, V.mem x U ∧ V.mem y W ∧ V.atPair R x y)
    (bounded : ∀ n, V.mem n V.omega → sharpEMCrossAt V G.C U W S T R B n) :
    sharpEMCross V G.C U W S T B := by
  obtain ⟨x,y,xu,yw,xy⟩ := old
  intro a b am bm row c cc
  obtain ⟨n,nw,read⟩ := sharp_actual_em_internal_prefix_decoder G cc
  obtain ⟨p,pm,ap,px⟩ := emCrossTrim am xu nw
  obtain ⟨q,qm,bq,qy⟩ := emCrossTrim bm yw nw
  have pq : sharpEMCrossRow V R B n p q := by
    intro h hw
    by_cases hn : V.mem h n
    · rw [← ap _ hn,← bq _ hn]
      exact .inr ⟨hn,row h hw⟩
    · rw [px _ hw hn,qy _ hw hn]
      exact .inl xy
  exact ((read _ _ _ _ _ f).2 a p am pm ap).trans
    ((bounded n nw p q pm qm pq c cc).trans ((read _ _ _ _ _ g).2 b q bm qm bq).symm)

end IU13B2.Dyadic.InternalTree.Loom
