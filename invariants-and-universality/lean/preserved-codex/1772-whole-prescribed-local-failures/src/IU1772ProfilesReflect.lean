import IU1772ProfilesJoin
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem Scheme.realize (W : Space M) (c : Capacity M n t e)
    {r₁ : El e → El e → Prop} (a : Scheme M t e r₁) :
    ∃ i j : El e, i.val ∈ j.val ∧ r₁ i j := by
  obtain ⟨C,R,q,m,b,w⟩ := a
  have em := c.upper.tm
  have o := c.upper.rt.1.1
  have cm := innovations_mem W em q.1
  have u := innovation_small W c q
  have both : Thin.Bounded e (R ∪ innovations e C) := by
    intro i ie
    obtain ⟨j,je,r⟩ := b i ie
    obtain ⟨k,ke,s⟩ := u i ie
    obtain ⟨a,ae,b,d⟩ := exceed W em c.upper.rt c.upper.nt c.lower.nt je ke
    exact ⟨a,ae,fun _ h g => (mem_union.mp g).elim
      (fun t => o.2.1 _ ae _ b _ (r _ h t)) (fun t => o.2.1 _ ae _ d _ (s _ h t))⟩
  obtain ⟨D,dn,i,hi⟩ := c.upper.room
  obtain ⟨z,k,cf,_⟩ := reflecting W em c.upper.rt c.upper.nt c.upper.reg dn hi
    (W.union m cm) both c.upper.nt
  obtain ⟨ze,hz,nz,l⟩ := mem_sep.mp k
  let Z : El e := ⟨z,ze⟩
  obtain ⟨p,pz,y⟩ := w Z hz nz cf (fun _ d _ g v => l _ d _ g (mem_union.mpr (.inl v)))
  obtain ⟨s,sz,ps⟩ := hz p pz
  have se := o.1 _ ze _ sz
  obtain ⟨_,_,v,_,_,r⟩ := q.2 s se
  obtain ⟨j,⟨je,b,min⟩,_⟩ := o.least (d := fun d => ∃ h : d ∈ e, v Z = v ⟨d,h⟩)
    ⟨z,ze,ze,rfl⟩
  obtain ⟨_,eq⟩ := b
  let J : El e := ⟨j,je⟩
  have jz : j ∈ z := by
    apply l s sz j je
    refine mem_union.mpr (.inr (rel_pair.mpr ⟨se,je,?_⟩))
    intro i ij h
    have ie := o.1 _ je _ ij
    exact min _ ij ⟨ie,eq.trans ((r J ⟨i,ie⟩).mp h)⟩
  exact ⟨J,Z,jz,y _ sz ps J jz ((r Z J).mpr eq)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
end
