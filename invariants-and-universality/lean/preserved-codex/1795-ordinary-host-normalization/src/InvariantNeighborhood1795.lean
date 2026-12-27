import LocalTopology1795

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
variable {h a b i j r s t v w U P Q : S.{u}} {d : Row.{u}} {H : Hosts V}

namespace Row

def nbhd (d : Row.{u}) (A : S.{u}) :=
  ∃ U ∈ d.opens, d.e ∈ U ∧ sub U A

/-- g⁻¹(xg) belongs to A whenever x does. -/
def invariant (d : Row.{u}) (A : S.{u}) :=
  ∀ x ∈ A, ∀ g ∈ d.X, ∀ r, d.inverses g r → ∀ t y,
    d.times x g t → d.times r t y → y ∈ A

def SIN (d : Row.{u}) (V : S.{u}) :=
  ∀ U ∈ d.opens, d.e ∈ U → ∃ A ∈ V, d.nbhd A ∧ sub A U ∧ d.invariant A

def symmetric (d : Row.{u}) (A : S.{u}) :=
  ∀ x ∈ A, ∀ y, d.inverses x y → y ∈ A

namespace Laws
variable (g : d.Laws V K)
include g

theorem cancelUnit (t : d.times a b a) : b.Equiv d.e := by
  obtain ⟨x,y,_⟩ := g.factors t
  obtain ⟨_,_,i⟩ := (g.unary.2 _ x).1
  have f := (g.invLaw i).2
  exact g.det (g.left _ y) ((g.assoc f t).mpr f)

theorem invOf (t : d.times a b d.e) : d.inverses a b := by
  obtain ⟨x,y,_⟩ := g.factors t
  obtain ⟨r,hr,i⟩ := (g.unary.2 _ x).1
  have q := g.det (g.left _ y) ((g.assoc (g.invLaw i).2 t).mpr (g.right _ hr))
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) q)).mpr i

theorem commute (n : d.invariant U) (x : a ∈ U) (m : d.times a b t) :
    ∃ y ∈ U, d.times b y t := by
  obtain ⟨_,hb,ht⟩ := g.factors m
  obtain ⟨r,hr,i⟩ := (g.unary.2 _ hb).1
  obtain ⟨y,_,q⟩ := g.total hr ht
  exact ⟨y,n _ x _ hb _ i _ _ m q,(g.assoc (g.invLaw i).1 q).mp (g.left _ ht)⟩

theorem symmetrize (c : Frame V m) (hu : U ∈ V) (nu : d.nbhd U) (n : d.invariant U) :
    ∃ A ∈ V, d.nbhd A ∧ sub A U ∧ d.symmetric A ∧ d.invariant A := by
  obtain ⟨S₀,hs,f⟩ := separate c hu (fun x => ∃ y ∈ U, d.inverses x y)
    ((con c hu).some ((con c g.inverse).edge (var c).wk (var c)))
  refine ⟨S₀,hs,?_,fun _ h => ((f _).mp h).1,?_,?_⟩
  · obtain ⟨_,o,e,s⟩ := nu
    obtain ⟨_,q,t,m⟩ := g.inversion (g.invOf (g.left _ g.unit)) o e
    obtain ⟨_,z,k⟩ := g.inter o q
    refine ⟨_,z,(k _).mpr ⟨e,t⟩,fun x hx => ?_⟩
    obtain ⟨u,v⟩ := (k _).mp hx
    obtain ⟨_,_,i⟩ := (g.unary.2 _ (g.subsets _ o _ u)).1
    exact (f _).mpr ⟨s _ u,_,s _ (m _ v _ i),i⟩
  · intro x hx y i
    obtain ⟨u,_,v,j⟩ := (f _).mp hx
    exact (f _).mpr ⟨(PSet.Mem.congr_left (unique g.unary j i)).mp v,
      _,u,g.invOf (g.invLaw i).2⟩
  intro x hx b hb r i t y xt ry
  obtain ⟨u,a,v,xa⟩ := (f _).mp hx
  have by' := (g.assoc (g.invLaw i).1 ry).mp (g.left _ (g.factors xt).2.2)
  obtain ⟨l,_,al⟩ := g.total (typed g.unary xa).2 hb
  obtain ⟨z,hz,bz⟩ := g.commute n v al
  have tz := (g.assoc xt bz).mpr ((g.assoc (g.invLaw xa).1 al).mp (g.left _ hb))
  obtain ⟨w,_,yz⟩ := g.total (g.factors by').2.1 (g.factors bz).2.1
  have eq := g.cancelUnit ((g.assoc by' yz).mp tz)
  exact (f _).mpr ⟨n _ u _ hb _ i _ _ xt ry,z,hz,
    g.invOf ((PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mp yz)⟩

end Laws
end Row

end IU1795.Ordinary.Normalize
end
