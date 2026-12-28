import PrepFusion1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {P : InternalForcing M} {G : Set P.Conditions} (B : Ground M l)
  {A : ZFSet.{u}}

def CompatibleAt (M C O a b : ZFSet.{u}) :=
  ∃ u ∈ M, u ∈ C ∧ pair u a ∈ O ∧ pair u b ∈ O

include B in
theorem ground_meet_below (g : Generic P G) (ha : A ∈ M)
    (p : P.Conditions) (hp : p ∈ G)
    (d : ∀ x : P.Conditions, P.le x p → ∃ q : P.Conditions, P.le q x ∧ q.val ∈ A) :
    ∃ q ∈ G, P.le q p ∧ q.val ∈ A := by
  let f := fun x => (x ∈ A ∧ pair x p.val ∈ P.orderCode) ∨
    ¬ CompatibleAt M P.carrier P.orderCode x p.val
  have pc := P.carrier_mem
  have po := P.order_mem
  have hm := P.down pc p.property
  have m : ZFSet.sep f P.carrier ∈ M := B.sep pc (by unfold f CompatibleAt; internal_def)
  obtain ⟨x,hx,l⟩ := g.meets m (fun _ h => (mem_sep.mp h).1) (by
    intro x
    by_cases t : CompatibleAt M P.carrier P.orderCode x.val p.val
    · obtain ⟨y,_,k,l,j⟩ := t
      obtain ⟨q,z,w⟩ := d ⟨_,k⟩ j
      exact ⟨q,P.trans (p := q) (q := ⟨_,k⟩) (r := x) z l,mem_sep.mpr
        ⟨q.property,.inl ⟨w,P.trans (p := q) (q := ⟨_,k⟩) (r := p) z j⟩⟩⟩
    exact ⟨x,P.refl _,mem_sep.mpr ⟨x.property,.inr t⟩⟩)
  rcases (mem_sep.mp l).2 with k|k
  · exact ⟨x,hx,k.2,k.1⟩
  obtain ⟨y,_,a,b⟩ := g.directed hx hp
  exact (k ⟨_,P.down pc y.property,y.property,a,b⟩).elim

include B in
theorem ground_avoid (g : Generic P G) (ha : A ∈ M) (k : ∀ p ∈ G, p.val ∉ A) :
    ∃ p ∈ G, ∀ q : P.Conditions, P.le q p → q.val ∉ A := by
  let f := fun p => p ∈ A ∨ ¬ ∃ x ∈ M, x ∈ P.carrier ∧ pair x p ∈ P.orderCode ∧ x ∈ A
  have pc := P.carrier_mem
  have po := P.order_mem
  have m : ZFSet.sep f P.carrier ∈ M := B.sep pc (by unfold f; internal_def)
  obtain ⟨p,hp,w⟩ := g.meets m (fun _ h => (mem_sep.mp h).1) (by
    intro p
    by_cases t : ∃ x ∈ M, x ∈ P.carrier ∧ pair x p.val ∈ P.orderCode ∧ x ∈ A
    · obtain ⟨x,_,u,v,z⟩ := t
      exact ⟨⟨x,u⟩,v,mem_sep.mpr ⟨u,.inl z⟩⟩
    exact ⟨p,P.refl _,mem_sep.mpr ⟨p.property,.inr t⟩⟩)
  exact ⟨p,hp,fun q le a => ((mem_sep.mp w).2.resolve_left (k p hp))
    ⟨_,P.down pc q.property,q.property,le,a⟩⟩

end IU1634.Internal
