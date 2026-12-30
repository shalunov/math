import SharpActualEMTailChange
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop}
  {A β i j U O C E S n k s t a b p d : V.obj}

/-- Arbitrary internal prefix of earlier coordinates. Every body,
including a nonstandard root and all assignments, uses the same tail. -/
theorem sharp_actual_em_last_selector (G : SharpEMDecoder V) (ab : V.sub A β)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (jj : J j) (f : sharpEMCutFrame V A j U O C E S)
    (ji : J i) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V U (fun x => J x ∧ V.mem x j) i n s)
    (lt : sharpEMFrameLater V U (fun x => J x ∧ V.mem x j) i n t)
    (kn : V.mem k n) (down : V.mem (V.app t k) (V.app s k))
    (rest : ∀ h, V.mem h n → h ≠ k → V.app s h = V.app t h)
    (last : ∀ h, V.mem h n → h ≠ k → V.mem h k) :
    sharpEMNegativeAgreement G A i n U O S s t := by
  obtain ⟨js,sj⟩ := (ls.2.1 _ kn).1
  have jt := (lt.2.1 _ kn).1.1
  have ch := sharp_actual_em_tail_change ab tail jt js jj (tail.ord _ jt).2 down sj f
  have ord := fun x (h : J x ∧ V.mem x j) => (tail.ord x h.1).1
  have ij : V.mem i j := by
    rcases sharp_actual_em_receiver_compare (tail.ord _ ji).1 (tail.ord _ js).1 with eq|lt'|gt
    · exact eq.symm ▸ sj
    · exact f.1.1.1 _ sj _ lt'
    · exact ((ls.2.1 _ kn).2 gt).elim
  intro a b am bm varies p d pc dc pd
  have mv := sharp_actual_em_change_last ord ⟨ji,ij⟩ nw kn last ls lt rest varies
  have agree := ch b a bm am (fun h hw => by
    rcases mv _ hw with ⟨e,r⟩|⟨l,r⟩
    · exact .inl ⟨e.symm,e ▸ r⟩
    · exact .inr ⟨r,l⟩) p ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ pc)
  exact (sharp_actual_em_negative_domain G f pc dc pd am).trans
    ((not_congr agree.symm).trans (sharp_actual_em_negative_domain G f pc dc pd bm).symm)

/-- The observed prefix is chosen from the root before the tuple,
coordinate or assignment is specified. A selector discrepancy needs
both an occurrence of the changed coordinate and a later fixed name
among the observed positions. -/
theorem sharp_actual_em_visible_later (G : SharpEMDecoder V) (ab : V.sub A β)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (jj : J j) (f : sharpEMCutFrame V A j U O C E S)
    (pc : V.mem p G.C) (dc : V.mem d G.C) (pd : V.atPair G.Bdy p d) :
    ∃ m, V.mem m V.omega ∧ ∀ (P : V.obj → Prop) i n s t k a b, V.Ordinal i → V.mem n V.omega →
      sharpEMFrameLater V U (fun x => P x ∧ V.mem x j) i n s →
      sharpEMFrameLater V U (fun x => P x ∧ V.mem x j) i n t →
      V.mem k n → J (V.app s k) → J (V.app t k) → V.mem (V.app t k) (V.app s k) →
      (∀ h, V.mem h n → h ≠ k → V.app s h = V.app t h) →
      V.Map a V.omega U → V.Map b V.omega U →
      (∀ h, V.mem h V.omega → sharpEMFrameVaries V A i n s t (V.app a h) (V.app b h)) →
      ¬ ((∃ x, sharpEMLeastFailure V U O S d a x) ↔ ∃ y, sharpEMLeastFailure V U O S d b y) →
      (∃ r, V.mem r m ∧ V.app a r = V.app s k ∧ V.app b r = V.app t k) ∧
      ∃ h l, V.mem h m ∧ V.mem l n ∧ V.mem k l ∧
        V.app a h = V.app s l ∧ V.app b h = V.app t l := by
  have cp : V.mem p C := (sharp_actual_em_internal_frame_codes G f.2).symm ▸ pc
  obtain ⟨m,mw,read⟩ := sharp_actual_em_internal_prefix f.2 cp
  refine ⟨m,mw,?_⟩
  intro P i n s t k a b oi nw ls lt kn js jt down rest am bm mv fail
  have diff : ¬ (V.atPair S p a ↔ V.atPair S p b) := fun e => fail
    ((sharp_actual_em_negative_domain G f pc dc pd am).trans
      ((not_congr e).trans (sharp_actual_em_negative_domain G f pc dc pd bm).symm))
  have hh := V.omega_ord.1 _ mw
  constructor
  · apply Classical.byContradiction
    intro none
    refine diff (read _ _ am bm ?_)
    intro h hm
    rcases mv _ (hh _ hm) with fixed|⟨l,ln,la,lb⟩
    · exact fixed.1
    by_cases e : l = k
    · subst l
      exact (none ⟨h,hm,la.symm,lb.symm⟩).elim
    exact la.symm.trans ((rest _ ln e).trans lb)
  apply Classical.byContradiction
  intro no
  obtain ⟨_,sj⟩ := (ls.2.1 _ kn).1
  obtain ⟨_,ti⟩ := lt.2.1 _ kn
  have ot := (tail.ord _ jt).1
  have it : V.sub i (V.app t k) := by
    rcases sharp_actual_em_receiver_compare oi ot with e|it|ti'
    · rw [e]; exact fun _ h => h
    · exact ot.1 _ it
    · exact (ti ti').elim
  have ch := sharp_actual_em_tail_change ab tail jt js jj (tail.ord _ jt).2 down sj f
  have lu := sharp_actual_em_order_last f.1.2
  have uc := sharp_marked_stage_is_member f.1.1 lu
  have au := (sharp_actual_em_history_mark ab f.1.1 (tail.ord _ jj).2 lu).2.1
  obtain ⟨r,_,rm,rt,_,ar⟩ := sharp_actual_em_inner_truncate uc au mw am
  obtain ⟨q,_,qm,qt,_,bq⟩ := sharp_actual_em_inner_truncate uc au mw bm
  apply diff
  refine (read r a rm am ar).symm.trans ((ch q r qm rm ?_ p cp).symm.trans (read q b qm bm bq))
  intro h hw
  by_cases hm : V.mem h m
  · rw [bq _ hm,ar _ hm]
    rcases mv h hw with ⟨eq,r⟩|⟨l,ln,la,lb⟩
    · exact .inl ⟨eq.symm,eq ▸ r.imp id (it _)⟩
    rcases (ord_mem V.omega_ord nw).2.2 _ _ ln kn with e|lk|kl
    · subst l
      exact .inr ⟨lb.symm,la.symm⟩
    · have ne : l ≠ k := fun e => IU16410.not_self V _ (e ▸ lk)
      exact .inl ⟨lb.symm.trans ((rest _ ln ne).symm.trans la),.inr
        (lb ▸ lt.2.2 _ _ ln kn lk)⟩
    · exact (no ⟨h,l,hm,ln,kl,la.symm,lb.symm⟩).elim
  exact .inl ⟨(qt _ hw hm).trans (rt _ hw hm).symm,.inl (qt _ hw hm)⟩
end IU13B2.Dyadic.InternalTree.Loom
