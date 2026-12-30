import SharpActualEMFrameGood
import SharpActualEMReceiverGround
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ U i n z t x y u v a b : V.obj} {J : V.obj → Prop}

/-- If a possibly nonordinal mark belongs to a moving ordinal, it is
itself an ordinal contained in γ and occurs at every point above γ. -/
theorem sharp_actual_em_frame_mark_member (og : V.Ordinal γ) (ag : V.sub A γ)
    (ou : V.Ordinal u) (gu : V.mem γ u) (ov : V.Ordinal v) (gv : V.mem γ v) :
    V.mem A u ↔ V.mem A v := by
  have go {p q : V.obj} (op : V.Ordinal p) (oq : V.Ordinal q)
      (gq : V.mem γ q) (ap : V.mem A p) : V.mem A q := by
    rcases sharp_em_transitive_subordinal (ord_mem op ap).1 og ag with rfl|h
    · exact gq
    · exact oq.1 _ gq _ h
  exact ⟨go ou ov gv,go ov ou gu⟩

private theorem emFrameFixed (og : V.Ordinal γ) (ag : V.sub A γ) (oi : V.Ordinal i)
    (fx : x = A ∨ V.mem x i)
    (ou : V.Ordinal u) (gu : V.mem γ u) (nu : ¬ V.mem u i)
    (ov : V.Ordinal v) (gv : V.mem γ v) (nv : ¬ V.mem v i) :
    x ≠ u ∧ x ≠ v ∧ (V.mem x u ↔ V.mem x v) ∧ ¬ V.mem u x ∧ ¬ V.mem v x := by
  rcases fx with rfl|xi
  · have apart {p : V.obj} (gp : V.mem γ p) : x ≠ p ∧ ¬ V.mem p x :=
      ⟨fun e => IU16410.not_self V _ (ag _ (e.symm ▸ gp)),
        fun pa => IU16410.not_self V _ (og.1 _ (ag _ pa) _ gp)⟩
    exact ⟨(apart gu).1,(apart gv).1,sharp_actual_em_frame_mark_member og ag ou gu ov gv,
      (apart gu).2,(apart gv).2⟩
  · have small {p : V.obj} (op : V.Ordinal p) (np : ¬ V.mem p i) : V.mem x p := by
      rcases sharp_actual_em_receiver_compare oi op with rfl|ip|pi
      · exact xi
      · exact op.1 _ ip _ xi
      · exact (np pi).elim
    exact ⟨fun e => nu (e ▸ xi),fun e => nv (e ▸ xi),iff_of_true (small ou nu) (small ov nv),
      fun ux => nu (oi.1 _ xi _ ux),fun vx => nv (oi.1 _ xi _ vx)⟩

/-- The extensional diagram of a pair of varying slots is unchanged
under any two increasing tuples, including internally nonstandard ones. -/
theorem sharp_actual_em_frame_slot_pair
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ p, J p → V.Ordinal p ∧ V.mem γ p)
    (ji : J i) (nw : V.mem n V.omega)
    (zl : sharpEMFrameLater V U J i n z) (tl : sharpEMFrameLater V U J i n t)
    (xy : sharpEMFrameVaries V A i n z t x y) (uv : sharpEMFrameVaries V A i n z t u v) :
    (x = u ↔ y = v) ∧ (V.mem x u ↔ V.mem y v) := by
  have cross {p k : V.obj} (fixed : p = A ∨ V.mem p i) (kn : V.mem k n) :=
    let l := ord _ (zl.2.1 k kn).1
    let r := ord _ (tl.2.1 k kn).1
    emFrameFixed og ag (ord _ ji).1 fixed l.1 l.2 (zl.2.1 _ kn).2 r.1 r.2 (tl.2.1 _ kn).2
  rcases xy with ⟨rfl,fx⟩|⟨k,kn,rfl,rfl⟩
  · rcases uv with ⟨rfl,_⟩|⟨l,ln,rfl,rfl⟩
    · exact ⟨Iff.rfl,Iff.rfl⟩
    · obtain ⟨left,right,m,_⟩ := cross fx ln
      exact ⟨iff_of_false left right,m⟩
  · rcases uv with ⟨rfl,fu⟩|⟨l,ln,rfl,rfl⟩
    · obtain ⟨left,right,_,nl,nr⟩ := cross fu kn
      exact ⟨iff_of_false (fun e => left e.symm) (fun e => right e.symm),iff_of_false nl nr⟩
    · have strict {p q : V.obj} (op : V.Ordinal p) (qp : V.mem q p) :
          p ≠ q ∧ ¬ V.mem p q :=
        ⟨fun e => IU16410.not_self V _ (e ▸ qp),
          fun pq => IU16410.not_self V _ (op.1 _ qp _ pq)⟩
      rcases (ord_mem V.omega_ord nw).2.2 _ _ kn ln with rfl|kl|lk
      · exact ⟨iff_of_true rfl rfl,iff_of_false (IU16410.not_self V _) (IU16410.not_self V _)⟩
      · have zk := zl.2.2 _ _ kn ln kl
        have tk := tl.2.2 _ _ kn ln kl
        exact ⟨iff_of_false (fun e => IU16410.not_self V _ (e ▸ zk))
          (fun e => IU16410.not_self V _ (e ▸ tk)),iff_of_true zk tk⟩
      · have sz := strict (ord _ (zl.2.1 _ kn).1).1 (zl.2.2 _ _ ln kn lk)
        have st := strict (ord _ (tl.2.1 _ kn).1).1 (tl.2.2 _ _ ln kn lk)
        exact ⟨iff_of_false sz.1 st.1,iff_of_false sz.2 st.2⟩

private theorem emFrameAtomicGo {el er ml mr mk c : V.obj}
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ p, J p → V.Ordinal p ∧ V.mem γ p)
    (ji : J i) (nw : V.mem n V.omega)
    (zl : sharpEMFrameLater V U J i n z) (tl : sharpEMFrameLater V U J i n t)
    (ma : V.Map a V.omega U) (mb : V.Map b V.omega U)
    (varies : ∀ p, V.mem p V.omega → sharpEMFrameVaries V A i n z t (V.app a p) (V.app b p))
    (h : sharpAtomic V el er ml mr mk A c a) :
    sharpAtomic V el er ml mr mk A c b := by
  have rel {p r : V.obj} (pr : V.atPair a p r) :
      sharpEMFrameVaries V A i n z t r (V.app b p) :=
    (map_at ma pr) ▸ varies _ (pair_domain ma pr).1
  have read {p r : V.obj} (pr : V.atPair a p r) := (mb.2 _ (pair_domain ma pr).1).2
  rcases h with ⟨p,q,r,lp,rq,pr,qr⟩|⟨p,q,r,s,lp,rq,pr,qs,rs⟩|⟨p,r,mp,pr,ra⟩
  · have e := (sharp_actual_em_frame_slot_pair og ag ord ji nw zl tl (rel pr) (rel qr)).1.mp rfl
    exact .inl ⟨p,q,_,lp,rq,read pr,e.symm ▸ read qr⟩
  · have m := (sharp_actual_em_frame_slot_pair og ag ord ji nw zl tl (rel pr) (rel qs)).2.mp rs
    exact .inr (.inl ⟨p,q,_,_,lp,rq,read pr,read qs,m⟩)
  · have fixed : sharpEMFrameVaries V A i n z t A A := .inl ⟨rfl,.inl rfl⟩
    have m := (sharp_actual_em_frame_slot_pair og ag ord ji nw zl tl (rel pr) fixed).2.mp ra
    exact .inr (.inr ⟨p,_,mp,read pr,m⟩)

/-- Equality, membership and the distinguished predicate are all
preserved for an arbitrary internal code and actual assignments. -/
theorem sharp_actual_em_frame_atoms
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (ord : ∀ p, J p → V.Ordinal p ∧ V.mem γ p)
    (ji : J i) (nw : V.mem n V.omega)
    (zl : sharpEMFrameLater V U J i n z) (tl : sharpEMFrameLater V U J i n t)
    (ma : V.Map a V.omega U) (mb : V.Map b V.omega U)
    (varies : ∀ p, V.mem p V.omega → sharpEMFrameVaries V A i n z t (V.app a p) (V.app b p))
    (el er ml mr mk c : V.obj) :
    sharpAtomic V el er ml mr mk A c a ↔ sharpAtomic V el er ml mr mk A c b := by
  refine ⟨emFrameAtomicGo og ag ord ji nw zl tl ma mb varies,
    emFrameAtomicGo og ag ord ji nw tl zl mb ma ?_⟩
  intro p pw
  rcases varies _ pw with ⟨e,fx⟩|⟨k,kn,l,r⟩
  · exact .inl ⟨e.symm,e ▸ fx⟩
  · exact .inr ⟨k,kn,r,l⟩

end IU13B2.Dyadic.InternalTree.Loom
