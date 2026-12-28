import FreshPoint1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A D O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B v s in
theorem high_stamp (xb : x ∈ b) (y : AtMost M a Y) (db : d ⊆ b)
    (m : AtMost M a d) (zb : z ∈ b) : ∃ K ∈ b, Stamped b F x K ∧ d ⊆ K ∧ z ⊆ K ∧ K ∉ Y := by
  obtain ⟨r,k,_⟩ := v.steps B
  have o := k.next.2.1.1
  have g := o.1 _ k.next.1 _ r.next.1
  obtain ⟨j,l,u⟩ := k.bound_set B g m db
  have small {i} (h : i ∈ b) : AtMost M a i :=
    ⟨B.transitive k.mem h,B.short k.next k.base.mem k.mem h⟩
  have w := y.sum B ((small zb).sum B (small l) k.base) k.base
  obtain ⟨K,a,⟨_,_,_,_,rfl,t⟩,n⟩ := slot_escape B k s.inject s.stamp k.mem xb w
  have h {i} (l : i ∈ b) (m : K ∉ i) : i ⊆ K := by
    rcases (o.2.2 _ a _ l).resolve_left m with e|v
    · exact e ▸ fun _ t => t
    exact fun _ t => o.2.1 _ a _ v _ t
  have d' := h l (fun r => n (mem_union.mpr (.inr (mem_union.mpr (.inr r)))))
  have eq := (pair_mem_prod.mp (pair_mem_prod.mp (s.inject.1.1 t)).1).2
  exact ⟨K,a,⟨_,eq,t⟩,fun _ t => d' (u t),
    h zb (fun r => n (mem_union.mpr (.inr (mem_union.mpr (.inl r))))),
    fun t => n (mem_union.mpr (.inl t))⟩

include B v in
theorem put_stamp {R S} (t : pair (pair A R) (pair D S) ∈ P.locked.carrier)
    (ic : i ∈ c) (kb : K ∈ b) (fresh : ∀ j, pair j K ∉ R) :
    ∃ p : P.locked.Conditions, pair p.val (pair (pair A R) (pair D S)) ∈ P.locked.orderCode ∧
      InThin M p.val i K := by
  obtain ⟨_,_,y,⟨_,am,_,rm,rfl,u⟩,⟨_,dm,_,sm,rfl,h⟩,_,_,_,_,⟨_,_,k⟩,⟨_,_,l⟩,sub⟩ :=
    (P.q.cond _).mp t
  obtain ⟨a,b⟩ := pair_inj.mp y
  obtain ⟨rfl,rfl⟩ := pair_inj.mp a
  obtain ⟨rfl,rfl⟩ := pair_inj.mp b
  obtain ⟨rfl,rfl⟩ := pair_inj.mp k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp l
  obtain ⟨x,z,_⟩ := v.steps B
  have a := u.grow B z (z.next.2.1.1.1 _ z.next.1 _ x.next.1) v.third.1 v.second.1 ic kb
  have b := h.grow B x x.next.1 v.third.1 v.second.1 ic kb
  have im := B.transitive v.third.1 ic
  have pm := B.space.pairing im (B.transitive v.second.1 kb)
  have a' := insert_in B.space im am
  have d' := insert_in B.space im dm
  have r' := insert_in B.space pm rm
  have s' := insert_in B.space pm sm
  have y := (P.q.cond _).mpr ⟨_,_,rfl,⟨_,a',_,r',rfl,a⟩,
    ⟨_,d',_,s',rfl,b⟩,_,r',_,s',⟨_,a',rfl⟩,⟨_,d',rfl⟩,
    fun _ u => mem_insert_iff.mpr ((mem_insert_iff.mp u).imp_right (fun t => sub t))⟩
  have w := B.space.pairing a' r'
  have k := B.space.pairing d' s'
  refine ⟨⟨_,y⟩,(P.q.order ⟨_,y⟩ ⟨_,t⟩).mpr ?_,_,k,_,s',⟨_,w,rfl⟩,⟨_,d',rfl⟩,mem_insert _ _⟩
  exact ⟨_,w,_,k,_,B.space.pairing am rm,_,B.space.pairing dm sm,rfl,rfl,
    ⟨_,a',_,r',_,am,_,rm,rfl,rfl,Locks.grow _ _ _ _ fresh⟩,
    ⟨_,d',_,s',_,dm,_,sm,rfl,rfl,Locks.grow _ _ _ _ (fun j t => fresh j (sub t))⟩⟩

end IU1634.Internal
