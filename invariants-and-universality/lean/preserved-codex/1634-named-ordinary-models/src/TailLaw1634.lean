import SpaceTest1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {P Q R : InternalForcing M} {G : Set R.Conditions}
  {V f r : ZFSet.{u}}

structure TailLaw (P R : InternalForcing M) (G : Set R.Conditions) (X : ZFSet.{u})
    (holds : ZFSet.{u} → Prop) : Prop where
  above : Above P R
  rows : RowBound P R (restrictFilter P G)
  sub : R.carrier ⊆ prod P.carrier X
  hit : ∀ (x : R.Conditions) (p : P.Conditions) d, x.val = pair p.val d →
    (x ∈ G ↔ p ∈ restrictFilter P G ∧ holds d)

variable (B : Ground M l)

include B in
theorem pair_law (w : IsPair P V f r R) (h : Above P R)
    (d : ClosedIn P) (g : Generic R G) :
    TailLaw P R G (records M V) (RealizedRecord P G) := by
  have sub : R.carrier ⊆ prod P.carrier (records M V) := by
    rw [w.carrier]
    exact fun _ l => (mem_sep.mp l).1
  refine ⟨h,w.rows B h d (h.generic B.space g),sub,?_⟩
  intro x p a e
  have m := (pair_mem_prod.mp (show pair p.val a ∈ prod P.carrier (records M V) from
    e ▸ sub x.property)).2
  have h' := B.transitive (B.transitive (B.transitive R.carrier_mem x.property)
    (show ({p.val,a} : ZFSet.{u}) ∈ x.val by rw [e]; exact mem_pair.mpr (.inr rfl)))
    (mem_pair.mpr (.inr rfl))
  constructor
  · intro i
    exact ⟨⟨x,i,p,_,h',e,P.refl _⟩,a,⟨x,i,p,e⟩,record_self B.space m⟩
  rintro ⟨⟨u,t,q,y,_,k,l⟩,b,⟨v,s,o,eq⟩,r⟩
  obtain ⟨z,c,i,j⟩ := g.directed t s
  obtain ⟨q',b',bm,e'⟩ := h.split z
  have le := P.trans (p := q') (q := q) (r := p) (h.mono z u q' q _ _ e' k i) l
  exact g.upward c ((w.order z x).mpr ⟨_,P.down P.carrier_mem q'.property,_,bm,
    _,P.down P.carrier_mem p.property,_,h',e',e,le,record_trans (record_down w j eq e') r⟩)

include B in
theorem cohen_law (w : IsProduct P Q R) (f : IsCohen M V omega Q)
    (d : ClosedIn P) (g : Generic R G) :
    TailLaw P R G Q.carrier (fun a => ∃ q ∈ w.right G, q.val = a) := by
  refine ⟨w.above,w.rows B f d (w.above.generic B.space g),by rw [w.carrier],?_⟩
  intro x p a e
  obtain ⟨y,q,rfl⟩ := w.unpack x
  have ep : y = p := Subtype.ext (pair_inj.mp e).1
  subst p
  rw [w.project_eq g,w.factors g,(pair_inj.mp e).2.symm]
  exact and_congr_right (fun _ => ⟨fun i => ⟨q,i,rfl⟩,fun ⟨_,i,h⟩ => (Subtype.ext h) ▸ i⟩)

end IU1634.Internal
