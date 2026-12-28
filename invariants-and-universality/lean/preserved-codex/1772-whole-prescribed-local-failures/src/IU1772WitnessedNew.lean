import IU1772PrescribedProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Witnessed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming Fusion.Crowns Fusion.Summits Fusion.Prescribed
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

theorem new_subset (d : Data M D L V T E J X Y) (h : Hyp M D L) (inc : M ⊆ N)
    (W : Space N) (hi : i ∈ D) (l : Labels L V T E i n t e) (te : Next N t e)
    (pow : PowerSize N n e) : ∃ x ∈ N, Sub x n ∧ x ∉ M := by
  have nm := d.space.down h.bound l.1
  have tm := d.space.down h.bound l.2.1
  have em := d.space.down h.bound l.2.2.1
  obtain ⟨s,_,ns,Y₀,ym,u,f,fm,inj,_⟩ := h.gch n nm (site_infinite d hi l).1
  have eq := next_unique ns (d.true_labels hi l).2.2.1
  subst s
  obtain ⟨A,am,v,b⟩ := pow
  by_contra! old
  have sub : A ⊆ Y₀ := by
    intro x xa
    have k := (v x (W.down am xa)).mp xa
    exact (u x (old _ (W.down am xa) k)).mpr k
  have j := compose_injections W (inc em) am (inc ym)
    (EqualSize.reverse W am (inc em) b) (identity_below W am sub)
  exact te.2.1.2 _ te.1 (compose_injections W (inc em) (inc ym) (inc tm) j ⟨_,inc fm,inj⟩)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Witnessed
end
