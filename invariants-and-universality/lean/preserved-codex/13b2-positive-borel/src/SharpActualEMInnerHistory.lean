import SharpActualEMInnerStock
import SharpMarkedActualLAgreement
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U A : V.obj} {I : V.obj → Prop}
/-- Assemble the old history by replacement over its proper initial
segments. The last value is a genuine old stage and hence belongs to
L[A]. This argument requires no Def closure for arbitrary foreign sets. -/
private theorem emOldHistoryAdvance
    (w : Nat → V.obj) (wc : ∀ n, sharpLiteralConstructible V A (w n))
    (read : ∀ i H, V.Ordinal i → sharpLiteralConstructible V A H →
      (sharpClassSat V.mem (sharpLiteralConstructible V A) (push H (push i w)) sharpFNewHistory ↔
        relativeHistory V (sharpMarkedDefBase V A) i H))
    {a F : V.obj} (oa : V.Ordinal a) (hF : relativeHistory V (sharpMarkedDefBase V A) a F)
    (old : ∀ i, V.mem i a → ∃ H, sharpLiteralConstructible V A H ∧
      relativeHistory V (sharpMarkedDefBase V A) i H) :
    sharpLiteralConstructible V A F := by
  let I := sharpLiteralConstructible V A
  let Step := sharpMarkedDefBase V A
  have ac := sharp_literal_constructible_all_ordinals V A oa
  have unique (u x y : V.obj) (hx : Step u x) (hy : Step u y) : x = y := by
    obtain ⟨_,_,one⟩ := sharp_marked_def_base_exists_unique V A u
    exact (one _ hx).trans (one _ hy).symm
  obtain ⟨C,cc,rows⟩ := sharp_marked_replacement V A a ac sharpFNewHistory w
    (fun i _ => wc i) (by
      intro i ia
      obtain ⟨H,hc,hH⟩ := old i ia
      have oi := ord_mem oa ia
      exact ⟨H,hc,(read i H oi hc).mpr hH,fun K kc k =>
        sharp_same_relative_history oi unique ((read i K oi kc).mp k) hH⟩)
  have rc (H : V.obj) : V.mem H C ↔ I H ∧ ∃ b, V.mem b a ∧ relativeHistory V Step b H := by
    rw [rows]
    exact and_congr_right fun hc => exists_congr fun b => and_congr_right fun ba =>
      read b H (ord_mem oa ba) hc
  have keep := hF
  obtain ⟨_,_,rfl,mF,_⟩ := hF
  let U := V.sUnion C
  have uc : I U := sharp_marked_union cc
  have ui (i y : V.obj) : V.atPair U i y ↔ V.mem i a ∧ V.atPair F i y := by
    change V.mem (V.ordered i y) (V.sUnion C) ↔ _
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨H,hc,ih⟩
      obtain ⟨_,b,ba,hH⟩ := (rc H).mp hc
      have agree := sharp_marked_histories_overlap oa (ord_mem oa ba) keep hH
      obtain ⟨_,_,rfl,mH,_⟩ := hH
      have ib := (pair_domain mH ih).1
      have ia : V.mem i a := ((V.mem_succ b i).mp ib).elim (oa.1 _ ba _) (fun e => e ▸ ba)
      have fi := (mF.2 i ((V.mem_succ a i).mpr (.inl ia))).2
      exact ⟨ia,agree _ _ _ fi ih ▸ fi⟩
    · rintro ⟨ia,ih⟩
      obtain ⟨H,hc,hH⟩ := old i ia
      have agree := sharp_marked_histories_overlap oa (ord_mem oa ia) keep hH
      have earlier := hH
      obtain ⟨_,_,rfl,mH,_⟩ := hH
      have hi := (mH.2 i ((V.mem_succ i i).mpr (.inr rfl))).2
      exact ⟨H,(rc H).mpr ⟨hc,i,ia,earlier⟩,(agree _ _ _ ih hi).symm ▸ hi⟩
  let x := V.app F a
  have ax : V.atPair F a x := (mF.2 a ((V.mem_succ a a).mpr (.inr rfl))).2
  have xc : I x := sharp_marked_stage_is_member oa ⟨F,keep,ax⟩
  let axP := V.ordered a x
  have axc : I axP := sharp_marked_ordered ac xc
  have eq : F = V.sUnion (V.pair U (V.singleton axP)) := by
    apply V.laws.ext
    intro p
    rw [V.laws.union_spec]
    constructor
    · intro pf
      obtain ⟨i,ii,rfl⟩ := mF.1 p pf
      rcases (V.mem_succ a i).mp ii with ia|rfl
      · exact ⟨U,(V.laws.pair_spec _ _ _).mpr (.inl rfl),(ui _ _).mpr ⟨ia,pf⟩⟩
      · exact ⟨V.singleton axP,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
    · rintro ⟨q,qp,pq⟩
      rcases (V.laws.pair_spec _ _ _).mp qp with rfl|rfl
      · obtain ⟨H,hc,pH⟩ := (V.laws.union_spec _ _).mp pq
        obtain ⟨_,b,ba,_,_,rfl,mH,_⟩ := (rc H).mp hc
        obtain ⟨i,ii,rfl⟩ := mH.1 _ pH
        exact ((ui _ _).mp pq).2
      · exact (((V.laws.pair_spec _ _ _).mp pq).elim id id).symm ▸ ax
  exact eq.symm ▸ sharp_marked_insert uc axc

/-- No external well-foundedness of the model is assumed. The set of
bad indices is cut inside the ambient model using the packed grammar. -/
theorem sharp_actual_em_old_history_in
    (w : Nat → V.obj) (wc : ∀ n, sharpLiteralConstructible V A (w n))
    (read : ∀ i H, V.Ordinal i → sharpLiteralConstructible V A H →
      (sharpClassSat V.mem (sharpLiteralConstructible V A) (push H (push i w)) sharpFNewHistory ↔
        relativeHistory V (sharpMarkedDefBase V A) i H))
    {a F : V.obj} (oa : V.Ordinal a) (hF : relativeHistory V (sharpMarkedDefBase V A) a F) :
    sharpLiteralConstructible V A F := by
  obtain ⟨p,compat⟩ := sharp_true_packed_marked_step V A
  have same : sharpPackedMarkedStepBase V p = sharpMarkedDefBase V A :=
    funext fun x => funext fun y => propext (compat x y)
  have ce : sharpPackedConstructible V p = sharpLiteralConstructible V A := by
    funext x
    apply propext
    unfold sharpPackedConstructible sharpLiteralConstructible
    rw [same]
  obtain ⟨Bad,rb⟩ := V.cut (V.succ a) (V.env p)
    (fun s => ∃ H, relativeHistory V (sharpPackedMarkedStepBase V (s 1)) (s 0) H ∧
      ¬ sharpPackedConstructible V (s 1) H)
    (D.some ((relative_history_parameter_definable (sharp_packed_marked_step_base_definable V)
      2 1 0).both (sharp_packed_constructible_definable V 2 0).neg))
  change ∀ i, V.mem i Bad ↔ V.mem i (V.succ a) ∧ ∃ H,
    relativeHistory V (sharpPackedMarkedStepBase V p) i H ∧ ¬ sharpPackedConstructible V p H at rb
  rw [same,ce] at rb
  refine Classical.byContradiction fun no => ?_
  have ab := (rb a).mpr ⟨(V.mem_succ _ _).mpr (.inr rfl),F,hF,no⟩
  obtain ⟨i,ib,min⟩ := V.laws.foundation Bad (nonempty_set ab)
  obtain ⟨ia,H,hH,hbad⟩ := (rb i).mp ib
  have oi := ord_mem (sharp_succ_ordinal oa) ia
  apply hbad
  refine emOldHistoryAdvance w wc read oi hH ?_
  intro j ji
  obtain ⟨K,hK⟩ := sharp_actual_marked_history_base V A j (ord_mem oi ji)
  exact ⟨K,Classical.byContradiction fun fail => min _ ji
    ((rb j).mpr ⟨(sharp_succ_ordinal oa).1 _ ia _ ji,K,hK,fail⟩),hK⟩

end IU13B2.Dyadic.InternalTree.Loom
