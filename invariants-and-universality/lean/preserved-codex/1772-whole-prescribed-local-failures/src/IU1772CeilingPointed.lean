import IU1772CeilingPreservation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


def SmallObject (N χ x : ZFSet.{u}) :=
  ∃ U ∈ N, Transitive U ∧ x ∈ U ∧ SmallIn N χ U

def sectionH (N χ : ZFSet.{u}) := ZFSet.sep (SmallObject N χ) N

theorem section_iff (W : Space N) : x ∈ sectionH N χ ↔ SmallObject N χ x :=
  mem_sep.trans ⟨fun h => h.2,fun h => by
    obtain ⟨U,m,t,l,s⟩ := h
    exact ⟨W.down m l,U,m,t,l,s⟩⟩

theorem section_transitive (W : Space N) : Transitive (sectionH N χ) := by
  intro x m y l
  obtain ⟨U,k,t,h,s⟩ := (section_iff W).mp m
  exact (section_iff W).mpr ⟨U,k,t,t _ h l,s⟩

def Link (U f j k : ZFSet.{u}) :=
  ∃ x ∈ U, ∃ y ∈ U, pair x j ∈ f ∧ pair y k ∈ f ∧ x ∈ y

def Presents (χ U f r : ZFSet.{u}) :=
  ∀ j ∈ χ, ∀ k ∈ χ, pair j k ∈ r ↔ Link U f j k

def Point (N χ z x : ZFSet.{u}) :=
  split N z fun i r => ∃ U ∈ N, ∃ b ∈ χ, ∃ f ∈ N,
    Transitive U ∧ x ∈ U ∧ Injects U b f ∧ pair x i ∈ f ∧ Presents χ U f r

theorem point_small (W : Space N) (oc : OrdinalSet χ) (p : Point N χ z x) :
    x ∈ sectionH N χ := by
  obtain ⟨_,_,_,_,_,U,m,b,k,f,fm,t,l,h,_,_⟩ := p
  exact (section_iff W).mpr ⟨U,m,t,l,b,k,oc.sub k,f,fm,h⟩

theorem back (o : OrdinalSet χ) (bc : b ∈ χ) (dc : d ∈ χ)
    (u : Transitive U) (a : Injects U b f) (h : Presents χ U f r)
    (p : Injects V d g) (k : Presents χ V g r) (xi : pair x i ∈ f) (yi : pair y i ∈ g)
    (wx : w ∈ x) :
    ∃ v ∈ y, ∃ j, pair w j ∈ f ∧ pair v j ∈ g := by
  obtain ⟨xu,ib⟩ := pair_mem_prod.mp (a.1.1 xi)
  have wu := u _ xu wx
  obtain ⟨j,wj,_⟩ := a.1.2 _ wu
  have jc := o.1 _ bc _ (pair_mem_prod.mp (a.1.1 wj)).2
  have ic := o.1 _ dc _ (pair_mem_prod.mp (p.1.1 yi)).2
  obtain ⟨v,_,z,_,vj,zi,l⟩ := (k _ jc _ ic).mp ((h _ jc _ ic).mpr ⟨w,wu,x,xu,wj,xi,wx⟩)
  exact ⟨v,p.2 _ _ _ zi yi ▸ l,j,wj,vj⟩

theorem unique_read (o : OrdinalSet χ) (bc : b ∈ χ) (dc : d ∈ χ)
    (u : Transitive U) (a : Injects U b f) (h : Presents χ U f r)
    (v : Transitive V) (p : Injects V d g) (k : Presents χ V g r)
    (xi : pair x i ∈ f) (yi : pair y i ∈ g) : x = y := by
  induction x using ZFSet.inductionOn generalizing i y with
  | _ x ih =>
    apply ZFSet.ext
    intro w
    constructor
    · intro l
      obtain ⟨z,m,j,s,t⟩ := back o bc dc u a h p k xi yi l
      exact (ih _ l s t).symm ▸ m
    intro l
    obtain ⟨z,m,j,s,t⟩ := back o dc bc v p k a h yi xi l
    exact ih _ m t s ▸ m

theorem point_single (o : OrdinalSet χ) (a : Point N χ z x) (b : Point N χ z y) :
    x = y := by
  obtain ⟨_,_,_,_,rfl,U,_,_,bc,_,_,u,_,f,xi,h⟩ := a
  obtain ⟨_,_,V,_,_,dc,_,_,v,_,g,yi,k⟩ := split_iff.mp b
  exact unique_read o bc dc u f h v g k xi yi

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
