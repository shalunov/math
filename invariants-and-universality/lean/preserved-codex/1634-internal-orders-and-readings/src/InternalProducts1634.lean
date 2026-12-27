import IUActualGround
import LMSW561634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

/- Filter projection for a ground Cartesian product. Both coordinate
filters meet the actual dense sets of the same transitive M. -/
structure IsProduct (P Q R : InternalForcing M) : Prop where
  carrier : R.carrier = prod P.carrier Q.carrier
  order : ∀ (p p' : P.Conditions) (q q' : Q.Conditions),
    pair (pair p.val q.val) (pair p'.val q'.val) ∈ R.orderCode ↔ P.le p p' ∧ Q.le q q'

namespace IsProduct
variable {P Q R : InternalForcing M} (h : IsProduct P Q R)
    {G : Set R.Conditions}

def pack (p : P.Conditions) (q : Q.Conditions) : R.Conditions :=
  ⟨pair p.val q.val,by rw [h.carrier]; exact pair_mem_prod.mpr ⟨p.property,q.property⟩⟩

theorem unpack (r : R.Conditions) : ∃ p q, r = h.pack p q := by
  have hr : r.val ∈ prod P.carrier Q.carrier := (congrArg (fun C => r.val ∈ C) h.carrier).mp r.property
  obtain ⟨p,hp,q,hq,e⟩ := mem_prod.mp hr
  exact ⟨⟨p,hp⟩,⟨q,hq⟩,Subtype.ext e⟩

def left (G : Set R.Conditions) : Set P.Conditions := {p | ∃ q, h.pack p q ∈ G}
def right (G : Set R.Conditions) : Set Q.Conditions := {q | ∃ p, h.pack p q ∈ G}

theorem factors (g : Generic R G) (p : P.Conditions) (q : Q.Conditions) :
    h.pack p q ∈ G ↔ p ∈ h.left G ∧ q ∈ h.right G := by
  refine ⟨fun e => ⟨⟨q,e⟩,⟨p,e⟩⟩,?_⟩
  rintro ⟨⟨v,hv⟩,⟨u,hu⟩⟩
  obtain ⟨r,hr,rv,ru⟩ := g.directed hv hu
  obtain ⟨a,b,rfl⟩ := h.unpack r
  exact g.upward hr ((h.order a p b q).mpr
    ⟨((h.order a p b v).mp rv).1,((h.order a u b q).mp ru).2⟩)

theorem project (b : GroundBase M) (g : Generic R G) :
    Generic P (h.left G) ∧ Generic Q (h.right G) := by
  obtain ⟨r,hr⟩ := g.nonempty
  obtain ⟨x,y,rfl⟩ := h.unpack r
  refine ⟨⟨⟨x,y,hr⟩,?_,?_,?_⟩,⟨⟨y,x,hr⟩,?_,?_,?_⟩⟩
  · rintro p p' ⟨q,hq⟩ ⟨q',hq'⟩
    obtain ⟨t,ht,htq,htq'⟩ := g.directed hq hq'
    obtain ⟨u,v,rfl⟩ := h.unpack t
    exact ⟨u,⟨v,ht⟩,((h.order u p v q).mp htq).1,((h.order u p' v q').mp htq').1⟩
  · rintro p p' ⟨q,hq⟩ hp
    exact ⟨q,g.upward hq ((h.order p p' q q).mpr ⟨hp,Q.refl q⟩)⟩
  · intro D hd sub dense
    have incl : prod D Q.carrier ⊆ R.carrier := by
      rw [h.carrier]
      intro t ht
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp ht
      exact pair_mem_prod.mpr ⟨sub hp,hq⟩
    obtain ⟨t,ht,ht'⟩ := g.meets (b.prod hd Q.carrier_mem) incl (by
      intro t
      obtain ⟨p,q,rfl⟩ := h.unpack t
      obtain ⟨a,ha,hD⟩ := dense p
      exact ⟨h.pack a q,(h.order a p q q).mpr ⟨ha,Q.refl q⟩,pair_mem_prod.mpr ⟨hD,q.property⟩⟩)
    obtain ⟨p,q,rfl⟩ := h.unpack t
    exact ⟨p,⟨q,ht⟩,(pair_mem_prod.mp ht').1⟩
  · rintro q q' ⟨p,hp⟩ ⟨p',hp'⟩
    obtain ⟨t,ht,htq,htq'⟩ := g.directed hp hp'
    obtain ⟨u,v,rfl⟩ := h.unpack t
    exact ⟨v,⟨u,ht⟩,((h.order u p v q).mp htq).2,((h.order u p' v q').mp htq').2⟩
  · rintro q q' ⟨p,hp⟩ hq
    exact ⟨p,g.upward hp ((h.order p p q q').mpr ⟨P.refl p,hq⟩)⟩
  · intro D hd sub dense
    have incl : prod P.carrier D ⊆ R.carrier := by
      rw [h.carrier]
      intro t ht
      obtain ⟨p,hp,q,hq,rfl⟩ := mem_prod.mp ht
      exact pair_mem_prod.mpr ⟨hp,sub hq⟩
    obtain ⟨t,ht,ht'⟩ := g.meets (b.prod P.carrier_mem hd) incl (by
      intro t
      obtain ⟨p,q,rfl⟩ := h.unpack t
      obtain ⟨a,ha,hD⟩ := dense q
      exact ⟨h.pack p a,(h.order p p a q).mpr ⟨P.refl p,ha⟩,pair_mem_prod.mpr ⟨p.property,hD⟩⟩)
    obtain ⟨p,q,rfl⟩ := h.unpack t
    exact ⟨q,⟨p,ht⟩,(pair_mem_prod.mp ht').2⟩
end IsProduct

end IU1634.Internal
