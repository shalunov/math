import IU1772HeadsEncode
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem decode (W : Space M) (k : Keys M H U A Y F)
    (p₀ : Valid M H U A p) (r₀ : Valid M H U A r)
    (a : Packing M H Y F p q) (b : Packing M H Y F r q) : p = r := by
  have sub {p r} (u : Valid M H U A p) (v : Valid M H U A r)
      (m : Packing M H Y F p q) (l : Packing M H Y F r q) : p ⊆ r := by
    intro z t
    obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod.mp (u.2.1.1 t)
    obtain ⟨g,gm,inj,w⟩ := k.2 _ hi
    obtain ⟨y,e,_⟩ := inj.1.2 _ (fiber_iff.mpr ⟨hx,u.2.2 t⟩)
    have hy := (pair_mem_prod.mp (inj.1.1 e)).2
    obtain ⟨s,_,j⟩ := v.valAt hi
    have d := (sent_iff W v hi gm w j).mp ((l _ hi _ hy).mp ((m _ hi _ hy).mpr
      ((sent_iff W u hi gm w t).mpr e)))
    rwa [inj.2 _ _ _ e d]
  exact ZFSet.ext fun _ => ⟨fun h => sub p₀ r₀ a b h,fun h => sub r₀ p₀ b a h⟩

variable (b₀ : Bank M H U A R)
theorem count (h : Hyp M D L) (iu : Indexed M U) (iy : Indexed M Y)
    (all : ∀ i ∈ H, Below M (fiber U A i) Y) (iz : Indexed M Z)
    (enclose : ∀ q ∈ M, IsFunc H Y q → q ∈ Z) :
    Below M b₀.forcing.carrier Z := by
  have W := b₀.space
  obtain ⟨F,k⟩ := keys b₀ h iu iy all
  let J₁ := pairSep (Packing M H Y F) b₀.forcing.carrier Z
  have v := (two b₀.dom iy.1).cons k.1
  have m : J₁ ∈ M := relation W b₀.forcing.carrier_mem iz.1 v _
    (Test.every W (parameter v 1).up.up (Test.every W (parameter v 2).up.up.up
      ((Test.edge W Slot.new.up Slot.new Slot.new.up.up).iff (sentTest W
        (parameter v 0).up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new))))
  refine thin_relation W b₀.forcing.carrier_mem iz m ?_ ?_
  · intro p x
    obtain ⟨q,qm,r,d⟩ := pack b₀ k iy.1 (b₀.carrier_read.mp x)
    have qz := enclose _ qm r
    exact ⟨q,qz,rel_pair.mpr ⟨x,qz,d⟩⟩
  intro p r q x y
  obtain ⟨a,_,s⟩ := rel_pair.mp x
  obtain ⟨b,_,t⟩ := rel_pair.mp y
  exact decode W k (b₀.carrier_read.mp a) (b₀.carrier_read.mp b) s t
end MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
end
