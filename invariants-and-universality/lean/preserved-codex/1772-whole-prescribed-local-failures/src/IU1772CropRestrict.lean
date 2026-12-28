import IU1772CropRetain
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
variable {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "E₁" => entries e t
local notation "D₁" => raw M (InternalForcing.carrier P) n t e
local notation "T₁" => tickets M D₁ V t (InternalForcing.orderCode P) B₀ Γ O₁ E₁ C₁
theorem horizontal (s : i ⊆ e) (jm : j ∈ M) (sj : j ⊆ i)
    (m : pair a f ∈ C₁) (k : pair a (trim j t f) ∈ (Prefix.stage d jm).carrier)
    (rj : r ∈ (Prefix.stage d jm).carrier) (l : pair (pair a f) r ∈ O₁) :
    pair (pair a (trim j t f)) r ∈ (Prefix.stage d jm).orderCode := by
  obtain ⟨b,_,g,_,rfl⟩ := mem_prod.mp (Prefix.bounded d rj)
  have u := promote d (im := im) s sj rj
  obtain ⟨v,w⟩ := (stage_order d m u).mp l
  have b' := ((stage_iff d jm (fun _ k => s (sj k))).mp rj).2.2.1
  exact (stage_order d k rj).mpr ⟨v,fun _ h => mem_inter.mpr ⟨w h,b' h⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end
