import IU1772TailsProduct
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
def Keys (M H U A Y F : ZFSet.{u}) :=
  F ∈ M ∧ ∀ i ∈ H, ∃ g ∈ M, Injects (fiber U A i) Y g ∧ ∀ x, pair i x ∈ F ↔ x = g

variable (b₀ : Bank M H U A R)
include b₀ in
theorem keys (h : Hyp M D L) (iu : Indexed M U) (iy : Indexed M Y)
    (all : ∀ i ∈ H, Below M (fiber U A i) Y) : ∃ F, Keys M H U A Y F := by
  have W := b₀.space
  have p := Indexed.product W h iu iy
  obtain ⟨K,po⟩ := W.power p.1
  let Z := pairSep (fun i f => ∃ X ∈ M, X = payload U A i ∧ Injects X Y f) H K
  have v := (two iu.1 b₀.allowed).cons iy.1
  have zm : Z ∈ M := relation W b₀.dom po.1 v _
    (((payloadTest W (parameter v 1).up.up.up (parameter v 2).up.up.up Slot.new.up.up
      Slot.new).and (Test.inj W Slot.new (parameter v 0).up.up.up Slot.new.up)).ex)
  have ex (i) (hi : i ∈ H) : ∃ f ∈ K, pair i f ∈ Z := by
    obtain ⟨f,m,e⟩ := all _ hi
    have fm : f ∈ K := by
      refine (po.2 _).mpr ⟨m,?_⟩
      intro z r
      obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp (e.1.1 r)
      exact pair_mem_prod.mpr ⟨(fiber_iff.mp a).1,b⟩
    exact ⟨_,fm,rel_pair.mpr ⟨hi,fm,_,b₀.fiber_mem hi,rfl,e⟩⟩
  obtain ⟨F,m,a,k⟩ := selected_fn W b₀.dom (Indexed.power W h p po) zm ex
  refine ⟨_,m,?_⟩
  intro i hi
  obtain ⟨g,t,r⟩ := a.2 _ hi
  obtain ⟨_,_,_,_,rfl,w⟩ := rel_pair.mp (k _ _ t)
  exact ⟨_,edge_right W m t,w,fun x => ⟨r x,fun u => u.symm ▸ t⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Heads
end
