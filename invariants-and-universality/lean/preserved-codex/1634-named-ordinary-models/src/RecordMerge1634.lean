import OpenWidth1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {V f r p b i j d t h z x y : ZFSet.{u}}
    (w : IsPair P V f r R)

include B in
theorem merge_fin (a : x ∈ fin M z) (b : y ∈ fin M z) : x ∪ y ∈ fin M z := by
  obtain ⟨s,m,k⟩ := fin_mem.mp a
  obtain ⟨t,n,f⟩ := fin_mem.mp b
  have q := B.space.union m n
  exact fin_mem.mpr ⟨fun _ h => (mem_union.mp h).elim (fun e => s e) (fun e => t e),q,
    B.finite_small q (by rw [coe_union]; exact (finite_domain k).union (finite_domain f))⟩

theorem avoid_more (s : b ⊆ d) (a : Avoid M ∅ one b x y) : Avoid M ∅ one d x y := by
  obtain ⟨_,m,_,n,_,l,w,_,z,k,_,u,p,q⟩ := a
  exact ⟨_,m,_,n,_,l,w,_,z,k,_,u,p,s q⟩

theorem past_more (s : RecordLe M d z) (a : Past M f r p z j) : Past M f r p d j := by
  intro x m y n b k e
  obtain ⟨_,t,u,_,w,g,h,q⟩ := a x m y n b k e
  exact ⟨_,t,u,_,w,g,record_trans s h,q⟩

include B in
theorem record_more {i' j'} (bm : b ∈ M) (im : i ∈ M) (jm : j ∈ M)
    (dm : d ∈ M) (nm : i' ∈ M) (tm : j' ∈ M) (u : b ⊆ d) (k : i ⊆ i') (l : j ⊆ j') :
    RecordLe M (tuple d i' j') (tuple b i j) :=
  ⟨_,dm,_,B.space.pairing nm tm,_,bm,_,B.space.pairing im jm,rfl,rfl,u,
    _,nm,_,tm,_,im,_,jm,rfl,rfl,k,l⟩

include w in
theorem entry_ok (a : Entry P V f r z p b i j) : z ∈ R.carrier := by
  rw [a.code,w.carrier,rel_mem]
  exact ⟨a.base,pair_mem_prod.mpr ⟨a.bits,pair_mem_prod.mpr ⟨a.pos,a.neg⟩⟩,
    _,(fin_mem.mp a.bits).2.1,_,(fin_mem.mp a.pos).2.1,_,(fin_mem.mp a.neg).2.1,
    rfl,a.func,a.past,a.apart⟩

include B w in
theorem same_base (a : Entry P V f r x p b i j) {i'} (k : Entry P V f r y p d i' t)
    (u : RecordLe M (tuple d i' t) (tuple b i j)) : pair y x ∈ R.orderCode := by
  have m := B.transitive P.carrier_mem a.base
  have am := B.space.pairing (fin_mem.mp a.bits).2.1
    (B.space.pairing (fin_mem.mp a.pos).2.1 (fin_mem.mp a.neg).2.1)
  have km := B.space.pairing (fin_mem.mp k.bits).2.1
    (B.space.pairing (fin_mem.mp k.pos).2.1 (fin_mem.mp k.neg).2.1)
  exact (w.order ⟨_,entry_ok w k⟩ ⟨_,entry_ok w a⟩).mpr
    ⟨_,m,_,km,_,m,_,am,k.code,a.code,P.refl ⟨_,a.base⟩,u⟩

include B w in
theorem record_merge (a : Entry P V f r x p b i j) (k : Entry P V f r y p d i t)
    (u : ¬ Clash (b : Set ZFSet.{u}) (d : Set ZFSet.{u})) :
    ∃ z ∈ R.carrier, pair z x ∈ R.orderCode ∧ pair z y ∈ R.orderCode := by
  have v := merge_fin B a.bits k.bits
  have n := merge_fin B a.neg k.neg
  have s := (fin_mem.mp a.pos).2.1
  have left := record_more B (fin_mem.mp a.bits).2.1 s (fin_mem.mp a.neg).2.1
    (fin_mem.mp v).2.1 s (fin_mem.mp n).2.1 (fun _ t => mem_union.mpr (.inl t))
    (fun _ h => h) (fun _ t => mem_union.mpr (.inl t))
  have right := record_more B (fin_mem.mp k.bits).2.1 s (fin_mem.mp k.neg).2.1
    (fin_mem.mp v).2.1 s (fin_mem.mp n).2.1 (fun _ t => mem_union.mpr (.inr t))
    (fun _ h => h) (fun _ t => mem_union.mpr (.inr t))
  have c : Entry P V f r (pair p (tuple (b ∪ d) i (j ∪ t))) p (b ∪ d) i (j ∪ t) := by
    refine ⟨a.base,v,a.pos,n,rfl,?_,?_,?_⟩
    · intro z m x l y s e f
      have eq {x y} (e : pair z x ∈ b) (f : pair z y ∈ d) : x = y :=
        Classical.byContradiction fun ne => u ⟨z,x,y,(pair_mem_prod.mp ((fin_mem.mp a.bits).1 e)).2,
          (pair_mem_prod.mp ((fin_mem.mp k.bits).1 f)).2,e,f,ne⟩
      rcases mem_union.mp e with e|e <;> rcases mem_union.mp f with f|f
      · exact a.func _ m _ l _ s e f
      · exact eq e f
      · exact (eq f e).symm
      exact k.func _ m _ l _ s e f
    · intro x m y l z s e
      exact (mem_union.mp e).elim (past_more left a.past _ m _ l _ s)
        (past_more right k.past _ m _ l _ s)
    intro x m y l z s w g e f
    rcases mem_union.mp e with e|e
    · exact avoid_more (fun _ h => mem_union.mpr (.inl h)) (a.apart _ m _ l _ s _ g e f)
    exact avoid_more (fun _ h => mem_union.mpr (.inr h)) (k.apart _ m _ l _ s _ g e f)
  exact ⟨_,entry_ok w c,same_base B w a c left,same_base B w k c right⟩

end IU1634.Internal
