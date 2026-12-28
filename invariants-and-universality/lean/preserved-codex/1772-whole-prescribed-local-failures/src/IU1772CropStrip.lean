import IU1772CropSigns
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def links (a b Z : ZFSet.{u}) := b ∩ prod (a ∩ Z) (a ∩ Z)
def strip (e t f Z : ZFSet.{u}) := f ∩ prod e (prod (insert t t) Z)
def cropped (e t p a b f Z : ZFSet.{u}) :=
  pair (pair p (pair (a ∩ Z) (links a b Z))) (strip e t f Z)

theorem links_at (hx : x ∈ a ∩ Z) (hy : y ∈ a ∩ Z) :
    pair x y ∈ links a b Z ↔ pair x y ∈ b :=
  mem_inter.trans (and_iff_left (pair_mem_prod.mpr ⟨hx,hy⟩))

theorem strip_sub : strip e t f Z ⊆ f := fun _ l => (mem_inter.mp l).1

theorem strip_restrict (i : ZFSet.{u}) :
    trim i t (strip e t f Z) = strip e t (trim i t f) Z := by
  apply ZFSet.ext
  intro x
  simp only [strip,trim,part,mem_inter]
  exact ⟨fun ⟨⟨k,m⟩,r⟩ => ⟨⟨k,r⟩,m⟩,fun ⟨⟨k,m⟩,r⟩ => ⟨⟨k,r⟩,m⟩⟩

theorem keep (sub : f ⊆ entries e t) (k : pair j (pair x z) ∈ f) (l : z ∈ Z) :
    pair j (pair x z) ∈ strip e t f Z := by
  obtain ⟨je,h⟩ := pair_mem_prod.mp (sub k)
  exact mem_inter.mpr ⟨k,pair_mem_prod.mpr ⟨je,pair_mem_prod.mpr ⟨(pair_mem_prod.mp h).1,l⟩⟩⟩

theorem strip_target (h : pair j (pair x z) ∈ strip e t f Z) : z ∈ Z :=
  (pair_mem_prod.mp (pair_mem_prod.mp (mem_inter.mp h).2).2).2

theorem strip_small (W : Space M) (hn : n ∈ M) (he : e ∈ M) (ht : t ∈ M)
    (zm : Z ∈ M) (h : f ∈ Short M n (entries e t)) :
    strip e t f Z ∈ Short M n (entries e t) := by
  obtain ⟨sub,m,s⟩ := short_iff.mp h
  have u := inter_mem W m (W.prod he (W.prod (insert_mem W ht ht) zm))
  exact short_iff.mpr ⟨fun _ k => sub (strip_sub k),u,small_sub W hn s u strip_sub⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
