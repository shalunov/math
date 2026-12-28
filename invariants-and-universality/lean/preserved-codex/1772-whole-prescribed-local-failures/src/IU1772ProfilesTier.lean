import IU1772ProfilesDomain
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

variable {v₁ v₂ : El e → ZFSet.{u}}

theorem tier_scheme (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (dt : D ∈ t) (hi : i ∈ D) (s : k ⊆ t)
    (a : Encoded M v₁) (f : Encoded M v₂)
    (p : ∀ j, Tier M e t k (v₁ j) (v₂ j)) :
    Scheme M t e (AgreeRows t v₁ v₂) := by
  have tm := c.lower.tm
  have b (j) := tier_size W h c (Encoded.mem W a j) (Encoded.mem W f j) (p j) s
  refine row_scheme W h c dt hi ⟨tm,identity_below W tm (fun _ k => k)⟩ a f
    (fun j => (p j).1) ?_ (fun j => (b j).1) (fun j => (b j).2)
  intro j x m
  obtain ⟨u,l,y,r,rfl⟩ := mem_prod.mp ((p j).2.1 m)
  exact pair_mem_prod.mpr ⟨(p j).1 l,r⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
end
