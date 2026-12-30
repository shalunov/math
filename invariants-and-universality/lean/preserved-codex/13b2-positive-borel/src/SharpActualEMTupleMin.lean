import SharpActualEMFrameGood
import SharpActualEMReceiverGround
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop} {U i n s t z : V.obj}

/-- Splice two internal maps using a set of natural coordinates.
The selection is a graph in the model, even at nonstandard lengths. -/
private theorem emTupleChoose {L : V.obj} {P : V.obj → Prop} (nw : V.mem n V.omega)
    (sm : V.Map s n U) (tm : V.Map t n U)
    (sel : ∀ h, V.mem h n → (V.mem h L ↔ V.mem h V.omega ∧ P h)) :
    ∃ p, V.Map p n U ∧ ∀ h, V.mem h n →
      (P h → V.app p h = V.app t h) ∧ (¬ P h → V.app p h = V.app s h) := by
  obtain ⟨p,r⟩ := V.relate n U (push L (push t (V.env s))) (fun u =>
    (V.mem (u 0) (u 2) ∧ V.atPair (u 3) (u 0) (u 1)) ∨
      (¬ V.mem (u 0) (u 2) ∧ V.atPair (u 4) (u 0) (u 1))) (by int16410)
  change V.Rel n U p (fun h x => (V.mem h L ∧ V.atPair t h x) ∨
    (¬ V.mem h L ∧ V.atPair s h x)) at r
  obtain ⟨pm,read⟩ := r.map (fun h hn => by
    by_cases hL : V.mem h L
    · refine ⟨_,(tm.2 _ hn).1,.inl ⟨hL,(tm.2 _ hn).2⟩,?_⟩
      rintro x _ (⟨_,hx⟩|⟨nh,_⟩)
      · exact (map_at tm hx).symm
      · exact (nh hL).elim
    · refine ⟨_,(sm.2 _ hn).1,.inr ⟨hL,(sm.2 _ hn).2⟩,?_⟩
      rintro x _ (⟨hL',_⟩|⟨_,hx⟩)
      · exact (hL hL').elim
      · exact (map_at sm hx).symm)
  refine ⟨p,pm,fun h hn => ?_⟩
  rcases read _ hn with ⟨hL,hx⟩|⟨nh,hx⟩
  · exact ⟨fun _ => (map_at tm hx).symm,fun no => (no ((sel h hn).mp hL).2).elim⟩
  · exact ⟨fun yes => (nh ((sel h hn).mpr ⟨V.omega_ord.1 _ nw _ hn,yes⟩)).elim,
      fun _ => (map_at sm hx).symm⟩

/-- The pointwise minimum of two later tuples is again strictly increasing. -/
theorem sharp_actual_em_tuple_min (ord : ∀ x, J x → V.Ordinal x) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V U J i n s) (lt : sharpEMFrameLater V U J i n t) :
    ∃ z, sharpEMFrameLater V U J i n z ∧ ∀ h, V.mem h n →
      (V.app z h = V.app s h ∨ V.app z h = V.app t h) ∧
      (V.app z h = V.app s h ∨ V.mem (V.app z h) (V.app s h)) ∧
      (V.app z h = V.app t h ∨ V.mem (V.app z h) (V.app t h)) := by
  obtain ⟨L,l⟩ := V.cut V.omega (push t (V.env s)) (fun u =>
    ∃ x y, V.atPair (u 1) (u 0) x ∧ V.atPair (u 2) (u 0) y ∧ V.mem x y) (by int16410)
  change ∀ h, V.mem h L ↔ V.mem h V.omega ∧ ∃ x y, V.atPair t h x ∧ V.atPair s h y ∧ V.mem x y at l
  have sel (h : V.obj) (hn : V.mem h n) : V.mem h L ↔ V.mem h V.omega ∧ V.mem (V.app t h) (V.app s h) := by
    refine (l _).trans (and_congr_right fun _ => ?_)
    constructor
    · rintro ⟨x,y,hx,hy,xy⟩
      rwa [map_at lt.1 hx,map_at ls.1 hy]
    · intro ts
      exact ⟨_,_,(lt.1.2 _ hn).2,(ls.1.2 _ hn).2,ts⟩
  obtain ⟨z,zm,read⟩ := emTupleChoose nw ls.1 lt.1 sel
  have low (h : V.obj) (hn : V.mem h n) :
      (V.app z h = V.app s h ∨ V.app z h = V.app t h) ∧
      (V.app z h = V.app s h ∨ V.mem (V.app z h) (V.app s h)) ∧
      (V.app z h = V.app t h ∨ V.mem (V.app z h) (V.app t h)) := by
    by_cases ts : V.mem (V.app t h) (V.app s h)
    · rw [(read _ hn).1 ts]
      exact ⟨.inr rfl,.inr ts,.inl rfl⟩
    · rw [(read _ hn).2 ts]
      refine ⟨.inl rfl,.inl rfl,?_⟩
      rcases sharp_actual_em_receiver_compare (ord _ (ls.2.1 _ hn).1)
        (ord _ (lt.2.1 _ hn).1) with e|st|bad
      · exact .inl e
      · exact .inr st
      · exact (ts bad).elim
  refine ⟨z,⟨zm,?_,?_⟩,low⟩
  · intro h hn
    rcases (low h hn).1 with e|e
    · rw [e]
      exact ls.2.1 _ hn
    · rw [e]
      exact lt.2.1 _ hn
  · intro h j hn jn hj
    rcases (low j jn).1 with e|e
    · rw [e]
      have sj := ls.2.2 _ _ hn jn hj
      rcases (low h hn).2.1 with eq|lt'
      · rwa [eq]
      · exact (ord _ (ls.2.1 _ jn).1).1 _ sj _ lt'
    · rw [e]
      have tj := lt.2.2 _ _ hn jn hj
      rcases (low h hn).2.2 with eq|lt'
      · rwa [eq]
      · exact (ord _ (lt.2.1 _ jn).1).1 _ tj _ lt'

/-- Take the lower tuple on the initial segment cut by k and the
upper tuple elsewhere. No comparison between k and n is needed. -/
theorem sharp_actual_em_tuple_mix (ord : ∀ x, J x → V.Ordinal x) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V U J i n s) (lz : sharpEMFrameLater V U J i n z)
    (le : ∀ h, V.mem h n → V.app z h = V.app s h ∨ V.mem (V.app z h) (V.app s h))
    (k : V.obj) (ok : V.Ordinal k) :
    ∃ p, sharpEMFrameLater V U J i n p ∧ ∀ h, V.mem h n →
      (V.mem h k → V.app p h = V.app z h) ∧ (¬ V.mem h k → V.app p h = V.app s h) := by
  obtain ⟨L,l⟩ := V.cut V.omega (V.env k) (fun u => V.mem (u 0) (u 1)) (by int16410)
  change ∀ h, V.mem h L ↔ V.mem h V.omega ∧ V.mem h k at l
  obtain ⟨p,pm,read⟩ := emTupleChoose nw ls.1 lz.1 (fun h _ => l h)
  refine ⟨p,⟨pm,?_,?_⟩,read⟩
  · intro h hn
    by_cases hk : V.mem h k
    · rw [(read _ hn).1 hk]
      exact lz.2.1 _ hn
    · rw [(read _ hn).2 hk]
      exact ls.2.1 _ hn
  · intro h j hn jn hj
    by_cases jk : V.mem j k
    · rw [(read _ hn).1 (ok.1 _ jk _ hj),(read _ jn).1 jk]
      exact lz.2.2 _ _ hn jn hj
    · rw [(read _ jn).2 jk]
      have sj := ls.2.2 _ _ hn jn hj
      by_cases hk : V.mem h k
      · rw [(read _ hn).1 hk]
        rcases le _ hn with eq|lt'
        · rwa [eq]
        · exact (ord _ (ls.2.1 _ jn).1).1 _ sj _ lt'
      · rwa [(read _ hn).2 hk]

end IU13B2.Dyadic.InternalTree.Loom
