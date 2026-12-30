import SharpActualEMCrossFront
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i K O C E S W n s t a b x y u z : V.obj}
  {H : V.obj → Prop}

/-- A fixed object in the cut belongs to a later ordinal exactly when
it is an ordinal. The later ordinal itself lies outside the cut. -/
private theorem crossAtomFixed (oi : V.Ordinal i) (tr : V.isTrans K)
    (seg : ∀ r, V.Ordinal r → (V.mem r K ↔ V.mem r i)) (fx : V.mem x K)
    (ou : V.Ordinal u) (nu : ¬ V.mem u i) (oz : V.Ordinal z) (nz : ¬ V.mem z i) :
    x ≠ u ∧ x ≠ z ∧ (V.mem x u ↔ V.mem x z) ∧ ¬ V.mem u x ∧ ¬ V.mem z x := by
  have uk : ¬ V.mem u K := fun h => nu ((seg _ ou).mp h)
  have zk : ¬ V.mem z K := fun h => nz ((seg _ oz).mp h)
  have side {p : V.obj} (op : V.Ordinal p) (np : ¬ V.mem p i) :
      V.mem x p ↔ V.Ordinal x := by
    refine ⟨fun e => ord_mem op e,?_⟩
    intro ox
    have xi := (seg _ ox).mp fx
    rcases sharp_actual_em_receiver_compare oi op with rfl|ip|pi
    · exact xi
    · exact op.1 _ ip _ xi
    · exact (np pi).elim
  exact ⟨fun e => uk (e ▸ fx),fun e => zk (e ▸ fx),(side ou nu).trans (side oz nz).symm,
    fun ux => uk (tr _ fx _ ux),fun zx => zk (tr _ fx _ zx)⟩

theorem sharp_actual_em_cross_slot_pair
    (q : SharpEMRealizationTest V A γ k v σ L Y H) (iy : V.mem i Y)
    (f : sharpEMCutFrame V A i K O C E S) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W (fun r => V.mem r Y) i n s)
    (lt : sharpEMFrameLater V W (fun r => V.mem r Y) i n t)
    (xy : sharpEMCrossVaries V K n s t x y) (uz : sharpEMCrossVaries V K n s t u z) :
    (x = u ↔ y = z) ∧ (V.mem x u ↔ V.mem y z) := by
  obtain ⟨tr,_,_,seg⟩ := sharp_actual_em_history_mark q.facts.mark f.1.1 (q.ord iy).2.1
    (sharp_actual_em_order_last f.1.2)
  have fixed {p h : V.obj} (pk : V.mem p K) (hn : V.mem h n) :=
    crossAtomFixed f.1.1 tr seg pk (q.ord (ls.2.1 _ hn).1).1 (ls.2.1 _ hn).2
      (q.ord (lt.2.1 _ hn).1).1 (lt.2.1 _ hn).2
  rcases xy with ⟨rfl,fx⟩|⟨h,hn,rfl,rfl⟩
  · rcases uz with ⟨rfl,_⟩|⟨l,ln,rfl,rfl⟩
    · exact ⟨Iff.rfl,Iff.rfl⟩
    · obtain ⟨left,right,m,_⟩ := fixed fx ln
      exact ⟨iff_of_false left right,m⟩
  · rcases uz with ⟨rfl,fu⟩|⟨l,ln,rfl,rfl⟩
    · obtain ⟨left,right,_,nl,nr⟩ := fixed fu hn
      exact ⟨iff_of_false (fun e => left e.symm) (fun e => right e.symm),iff_of_false nl nr⟩
    · have ord (r) (hr : V.mem r Y) : V.Ordinal r ∧ V.mem γ r :=
        ⟨(q.ord hr).1,(q.ord hr).2.1⟩
      exact sharp_actual_em_frame_slot_pair q.facts.bound q.facts.mark ord iy nw ls lt
        (.inr ⟨h,hn,rfl,rfl⟩) (.inr ⟨l,ln,rfl,rfl⟩)

private theorem crossAtomicGo {el er ml mr mk c : V.obj}
    (q : SharpEMRealizationTest V A γ k v σ L Y H) (iy : V.mem i Y)
    (f : sharpEMCutFrame V A i K O C E S) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W (fun r => V.mem r Y) i n s)
    (lt : sharpEMFrameLater V W (fun r => V.mem r Y) i n t)
    (ab : sharpEMCrossPair V W K n s t a b)
    (h : sharpAtomic V el er ml mr mk A c a) : sharpAtomic V el er ml mr mk A c b := by
  obtain ⟨ma,mb,varies⟩ := ab
  have rel {p r : V.obj} (pr : V.atPair a p r) :
      sharpEMCrossVaries V K n s t r (V.app b p) :=
    (map_at ma pr) ▸ varies _ (pair_domain ma pr).1
  have read {p r : V.obj} (pr : V.atPair a p r) := (mb.2 _ (pair_domain ma pr).1).2
  rcases h with ⟨p,j,r,lp,rq,pr,qr⟩|⟨p,j,r,w,lp,rq,pr,qs,rs⟩|⟨p,r,mp,pr,ra⟩
  · have e := (sharp_actual_em_cross_slot_pair q iy f nw ls lt (rel pr) (rel qr)).1.mp rfl
    exact .inl ⟨p,j,_,lp,rq,read pr,e.symm ▸ read qr⟩
  · have m := (sharp_actual_em_cross_slot_pair q iy f nw ls lt (rel pr) (rel qs)).2.mp rs
    exact .inr (.inl ⟨p,j,_,_,lp,rq,read pr,read qs,m⟩)
  · have ak := (sharp_actual_em_history_mark q.facts.mark f.1.1 (q.ord iy).2.1
      (sharp_actual_em_order_last f.1.2)).2.1
    have fixed : sharpEMCrossVaries V K n s t A A := .inl ⟨rfl,ak⟩
    have m := (sharp_actual_em_cross_slot_pair q iy f nw ls lt (rel pr) fixed).2.mp ra
    exact .inr (.inr ⟨p,_,mp,read pr,m⟩)

theorem sharp_actual_em_cross_atoms
    (q : SharpEMRealizationTest V A γ k v σ L Y H) (iy : V.mem i Y)
    (f : sharpEMCutFrame V A i K O C E S) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W (fun r => V.mem r Y) i n s)
    (lt : sharpEMFrameLater V W (fun r => V.mem r Y) i n t)
    (ab : sharpEMCrossPair V W K n s t a b) (EL ER ML MR Mk p : V.obj) :
    sharpAtomic V EL ER ML MR Mk A p a ↔ sharpAtomic V EL ER ML MR Mk A p b :=
  ⟨crossAtomicGo q iy f nw ls lt ab,crossAtomicGo q iy f nw lt ls ab.symm⟩

theorem sharp_actual_em_cross_push
    (ab : sharpEMCrossPair V W K n s t a b) (xy : sharpEMCrossVaries V K n s t x y)
    (um : V.Map u V.omega W) (vm : V.Map v V.omega W)
    (au : sharpAssignmentPush V a u x) (bv : sharpAssignmentPush V b v y) :
    sharpEMCrossPair V W K n s t u v := by
  refine ⟨um,vm,?_⟩
  intro h hw
  rcases V.pred h hw with rfl|⟨l,lw,rfl⟩
  · rw [map_at um au.1,map_at vm bv.1]
    exact xy
  · rw [map_at um (au.2 _ _ _ lw rfl (ab.1.2 _ lw).2),
      map_at vm (bv.2 _ _ _ lw rfl (ab.2.1.2 _ lw).2)]
    exact ab.2.2 l lw

end IU13B2.Dyadic.InternalTree.Loom
