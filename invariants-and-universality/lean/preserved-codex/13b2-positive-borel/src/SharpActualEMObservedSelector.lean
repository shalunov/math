import SharpActualEMTailSupport
import SharpActualEMObserved
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop}
  {A β i j U O C E S n k s t a b p d : V.obj}

/-- At the actual decoder, a discrepancy on the tail must read either
a later point outside the tail or infinitely many distinct later points
in the external sense. The reading prefix may be nonstandard. -/
theorem sharp_actual_em_visible_support (G : SharpEMDecoder V) (ab : V.sub A β)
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
      ((∃ v, v ∈ sharpEMObserved V m n s t k a b ∧ ¬ J v) ∨
        (sharpEMObserved V m n s t k a b).Infinite) := by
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
  by_cases inside : ∀ v, v ∈ sharpEMObserved V m n s t k a b → J v
  case neg =>
    left
    apply Classical.byContradiction
    intro none
    exact inside (fun v hv => Classical.byContradiction fun out => none ⟨v,hv,out⟩)
  right
  intro finite
  obtain ⟨_,z,supp,contains⟩ := sharp_actual_em_observed_support f.1.1 ls kn finite inside
  obtain ⟨_,sj⟩ := (ls.2.1 _ kn).1
  obtain ⟨_,ti⟩ := lt.2.1 _ kn
  have ot := (tail.ord _ jt).1
  have it : V.sub i (V.app t k) := by
    rcases sharp_actual_em_receiver_compare oi ot with e|it|ti'
    · rw [e]; exact fun _ h => h
    · exact ot.1 _ it
    · exact (ti ti').elim
  have ch := sharp_actual_em_tail_support ab tail jt js jj (tail.ord _ jt).2 down sj supp f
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
    · exact .inl ⟨eq.symm,eq ▸ r.imp id (fun h => .inl (it _ h))⟩
    rcases (ord_mem V.omega_ord nw).2.2 _ _ ln kn with e|lk|kl
    · subst l
      exact .inr ⟨lb.symm,la.symm⟩
    · have ne : l ≠ k := fun e => IU16410.not_self V _ (e ▸ lk)
      exact .inl ⟨lb.symm.trans ((rest _ ln ne).symm.trans la),.inr
        (.inl (lb ▸ lt.2.2 _ _ ln kn lk))⟩
    · have ne : l ≠ k := fun e => IU16410.not_self V _ (e ▸ kl)
      have agree := (rest _ ln ne).symm
      obtain ⟨p,ep⟩ := contains _ ⟨h,l,hm,ln,kl,la.symm,lb.symm,rfl⟩
      exact .inl ⟨lb.symm.trans (agree.trans la),.inr
        (.inr ⟨p,lb.symm.trans (agree.trans ep)⟩)⟩
  exact .inl ⟨(qt _ hw hm).trans (rt _ hw hm).symm,.inl (qt _ hw hm)⟩
/-- The positive selector conclusion still allows unboundedly many earlier
names and arbitrary unused later entries. The condition is on distinct
observed names in the reading prefix alone. -/
theorem sharp_actual_em_observed_selector (G : SharpEMDecoder V) (ab : V.sub A β)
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
      (sharpEMObserved V m n s t k a b).Finite →
      (∀ v, v ∈ sharpEMObserved V m n s t k a b → J v) →
      ((∃ x, sharpEMLeastFailure V U O S d a x) ↔ ∃ y, sharpEMLeastFailure V U O S d b y) := by
  obtain ⟨m,mw,fail⟩ := sharp_actual_em_visible_support G ab tail jj f pc dc pd
  refine ⟨m,mw,?_⟩
  intro P i n s t k a b oi nw ls lt kn js jt down rest am bm mv finite inside
  apply Classical.byContradiction
  intro no
  obtain ⟨_,out|inf⟩ := fail P i n s t k a b oi nw ls lt kn js jt down rest am bm mv no
  · obtain ⟨v,hv,ne⟩ := out
    exact ne (inside _ hv)
  · exact inf finite

end IU13B2.Dyadic.InternalTree.Loom
