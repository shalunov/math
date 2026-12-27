import StageOrders1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
/- Projection onto the literal first coordinate. Compatible with
both a Cartesian product and the order on dependent records. -/
structure Above (P R : InternalForcing M) : Prop where
  split : ∀ r : R.Conditions, ∃ p : P.Conditions, ∃ d ∈ M, r.val = pair p.val d
  mono : ∀ (r s : R.Conditions) (p q : P.Conditions) d e,
    r.val = pair p.val d → s.val = pair q.val e → R.le r s → P.le p q
  move : ∀ (r : R.Conditions) (p q : P.Conditions) d, r.val = pair p.val d →
    P.le q p → ∃ s : R.Conditions, R.le s r ∧ s.val = pair q.val d

variable {P Q R : InternalForcing M} {G : Set R.Conditions}

def restrictFilter (P : InternalForcing M) {R : InternalForcing M}
    (G : Set R.Conditions) : Set P.Conditions :=
  {q | ∃ r ∈ G, ∃ p : P.Conditions, ∃ d ∈ M, r.val = pair p.val d ∧ P.le p q}

theorem Above.generic (h : Above P R) (U : Space M) (g : Generic R G) :
    Generic P (restrictFilter P G) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨r,hr⟩ := g.nonempty
    obtain ⟨p,d,hd,e⟩ := h.split r
    exact ⟨p,r,hr,p,d,hd,e,P.refl _⟩
  · rintro a b ⟨r,hr,p,d,_,er,ep⟩ ⟨s,hs,q,e,_,es,eq⟩
    obtain ⟨t,ht,tr,ts⟩ := g.directed hr hs
    obtain ⟨u,i,hi,et⟩ := h.split t
    exact ⟨u,⟨t,ht,u,i,hi,et,P.refl _⟩,
      P.trans (p := u) (q := p) (r := a) (h.mono t r u p i d et er tr) ep,
      P.trans (p := u) (q := q) (r := b) (h.mono t s u q i e et es ts) eq⟩
  · rintro a b ⟨r,hr,p,d,hd,er,ep⟩ l
    exact ⟨r,hr,p,d,hd,er,P.trans (p := p) (q := a) (r := b) ep l⟩
  intro D hd sub dense
  have v := two hd hd
  obtain ⟨A,ha,a⟩ := select U R.carrier_mem v
    (Test.someIn U (parameter v 0) (Test.ex (Test.pairIs U Slot.new.up Slot.new input.up.up)))
  obtain ⟨r,hr,ar⟩ := g.meets ha (fun z hz => ((a z).mp hz).1) (by
    intro r
    obtain ⟨p,d,hm,e⟩ := h.split r
    obtain ⟨q,hq,hq'⟩ := dense p
    obtain ⟨s,l,eq⟩ := h.move r p q d e hq
    exact ⟨s,l,(a _).mpr ⟨s.property,_,hq',_,hm,eq⟩⟩)
  obtain ⟨_,p,hp,d,hm,er⟩ := (a _).mp ar
  exact ⟨⟨_,sub hp⟩,⟨r,hr,⟨_,sub hp⟩,d,hm,er,P.refl _⟩,hp⟩

theorem IsProduct.above (h : IsProduct P Q R) : Above P R := by
  refine ⟨?_,?_,?_⟩
  · intro r
    obtain ⟨p,q,rfl⟩ := h.unpack r
    exact ⟨p,_,Q.down Q.carrier_mem q.property,rfl⟩
  · intro r s p q d e hr hs rs
    obtain ⟨a,b,rfl⟩ := h.unpack r
    obtain ⟨c,f,rfl⟩ := h.unpack s
    have k : a = p := Subtype.ext (pair_inj.mp hr).1
    have l : c = q := Subtype.ext (pair_inj.mp hs).1
    subst p; subst q
    exact ((h.order a c b f).mp rs).1
  intro r p q d er le
  obtain ⟨a,b,rfl⟩ := h.unpack r
  have k : a = p := Subtype.ext (pair_inj.mp er).1
  subst p
  exact ⟨h.pack q b,(h.order q a b b).mpr ⟨le,Q.refl b⟩,
    congrArg (pair q.val) (pair_inj.mp er).2⟩

theorem IsProduct.project_eq (h : IsProduct P Q R) (g : Generic R G) :
    restrictFilter P G = h.left G := by
  ext p
  constructor
  · rintro ⟨r,hr,q,d,_,e,l⟩
    obtain ⟨a,b,rfl⟩ := h.unpack r
    have k : a = q := Subtype.ext (pair_inj.mp e).1
    subst q
    exact ⟨b,g.upward hr ((h.order a p b b).mpr ⟨l,Q.refl b⟩)⟩
  rintro ⟨q,hq⟩
  exact ⟨_,hq,p,_,Q.down Q.carrier_mem q.property,rfl,P.refl _⟩

end IU1634.Internal
