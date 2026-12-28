import IU1772CanopyMaps
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


structure Atlas (N r O t k Δ T U I : ZFSet.{u}) : Prop extends PaletteBound.Cut N r O t k where
  index : Δ ∈ N
  tau : T ∈ N
  localGraphs : Hosts N r k U
  charts : Maps N r k I
  covered : ∀ a b c, Band N r k a b → ChoiceAt Δ T a b c → Roof N a b c

theorem atlas (d : LimitBase N r O) (sq : Squares N r) (su : PaletteBound.Successors N r)
    (dm : Δ ∈ N) (od : OrdinalSet Δ) (sc : Scale N Δ L V) (tr : JumpRow N Δ L V T)
    (ar : ArithmeticPart N Δ V) (u : ∀ b ∈ N, Infinite N b →
      ((∃ H ∈ N, Universal N b H) ↔ b ∉ J))
    (nf : ¬ Fixed N r) (no : ¬ CofSelected J r) :
    ∃ t k U I, Atlas N r O t k Δ T U I := by
  unfold CofSelected at no
  push Not at no
  obtain ⟨x,xr,avoid⟩ := no
  obtain ⟨t,k,h,xt⟩ := threshold d sq su od sc ar nf xr
  have all (b) (g : b ∈ bands N r k) : ∃ H ∈ N, Universal N b H := by
    obtain ⟨a,p⟩ := (bands_iff d.sing.1.1.1).mp g
    have kb := band_k p (next_inf h.inf h.jump)
    have tk := h.jump.1
    have o := p.2.2.2.2.1.1
    exact (u _ (d.space.down d.rm p.1) (next_inf p.2.1 p.2.2.2)).mpr fun j =>
      avoid _ p.1 j (o.1 _ (o.1 _ kb _ tk) _ xt)
  obtain ⟨U,f⟩ := hosts h all
  obtain ⟨I,m⟩ := maps h
  exact ⟨_,_,_,_,h,dm,tr.1,f,m,fun _ _ _ => roof h od sc tr ar⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
end
