import InvariantNeighborhood1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Normalize
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Rl J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
variable {h a b i j s t v w U P Q : S.{u}} {d : Row.{u}} {H : Hosts V}

/-- Only the smaller open is required to have an old index. -/
structure Control (d : Row.{u}) (i j A : S.{u}) : Prop where
  inside : ∀ x, d.atIndex j x → x ∈ A
  symmetric : d.symmetric A
  invariant : d.invariant A
  square : ∀ a ∈ A, ∀ b ∈ A, ∀ w, d.times a b w → d.atIndex i w

theorem control (c : Frame V m) (g : d.Laws V K) (n : d.SIN V) (t : d.atIndex i d.e) :
    ∃ j ∈ K, d.atIndex j d.e ∧ ∃ A ∈ V, d.nbhd A ∧ Control d i j A := by
  obtain ⟨_,o,b,e⟩ := t
  obtain ⟨_,q,u,sq⟩ := g.smallSquare o e
  obtain ⟨_,hv,v,bv,nv⟩ := n _ q u
  obtain ⟨A,ha,na,sa,sy,inv⟩ := g.symmetrize c hv v nv
  obtain ⟨_,w,t,s⟩ := na
  obtain ⟨j,hj,_,z,k,l,r⟩ := g.globalBase _ w _ t
  exact ⟨j,g.bounded _ hj,⟨_,z,k,l⟩,A,ha,⟨_,w,t,s⟩,
    fun _ x => s _ (r _ ((g.inOpen k).mp x)),sy,inv,fun _ x _ y _ m =>
      (g.inOpen b).mpr (sq _ (bv _ (sa _ x)) _ (bv _ (sa _ y)) _ m)⟩

namespace Control
variable (r : Control d i j U) (g : d.Laws V K) (p : Reads H h d)
include r g p

theorem shrink : H.shrink h i j := by
  intro x _ px y _ _ z _ _ u
  obtain ⟨a,ha,xa⟩ := (p.near g).mp u
  have x' := (p.pt _).mp px
  have a' := (g.basicPoint ha).2
  constructor
  · intro v
    obtain ⟨b,hb,xb⟩ := (p.near g).mp v
    obtain ⟨s,hs,as'⟩ := (g.unary.2 _ a').1
    obtain ⟨w,_,sb⟩ := g.total hs (g.basicPoint hb).2
    have ys := (g.assoc xa (g.invLaw as').1).mpr (g.right _ x')
    exact (p.near g).mpr ⟨w,r.square _ (r.symmetric _ (r.inside _ ha) _ as')
      _ (r.inside _ hb) _ sb,(g.assoc ys sb).mp xb⟩
  intro v
  obtain ⟨b,hb,yb⟩ := (p.near g).mp v
  obtain ⟨w,_,ab⟩ := g.total a' (g.basicPoint hb).2
  exact (p.near g).mpr ⟨w,r.square _ (r.inside _ ha) _ (r.inside _ hb) _ ab,
    (g.assoc xa ab).mp yb⟩

theorem uniformMul : H.uniformMul h i j := by
  intro x _ _ y _ py z _ _ x' _ _ y' _ _ z' _ _ m m' u v
  obtain ⟨a,ha,xa⟩ := (p.near g).mp u
  obtain ⟨b,hb,yb⟩ := (p.near g).mp v
  have a' := (g.basicPoint ha).2
  have b' := (g.basicPoint hb).2
  obtain ⟨t,ht,ay⟩ := g.total a' ((p.pt _).mp py)
  obtain ⟨k,hk,yk⟩ := g.commute r.invariant (r.inside _ ha) ay
  obtain ⟨w,_,kb⟩ := g.total (g.factors yk).2.1 b'
  obtain ⟨l,_,tb⟩ := g.total ht b'
  have xl := (g.assoc xa ((g.assoc ay yb).mp tb)).mp ((p.mul _ _ _).mp m')
  exact (p.near g).mpr ⟨w,r.square _ hk _ (r.inside _ hb) _ kb,
    (g.assoc ((p.mul _ _ _).mp m) ((g.assoc yk kb).mp tb)).mpr xl⟩

end Control

theorem Reads.uniform (p : Reads H h d) (c : Frame V m) (g : d.Laws V K) (n : d.SIN V) :
    H.uniform K h d.e := by
  intro i _ u
  obtain ⟨j,hj,t,_,_,_,r⟩ := control c g n ((p.basic _ _).mp u)
  exact ⟨j,hj,(p.basic _ _).mpr t,r.shrink g p,r.uniformMul g p⟩

end IU1795.Ordinary.Normalize
end
