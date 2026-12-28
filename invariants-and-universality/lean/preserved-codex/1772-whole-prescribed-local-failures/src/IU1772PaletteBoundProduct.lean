import IU1772PaletteBoundGap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PaletteBound
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


structure Cut (N r O t k : ZFSet.{u}) : Prop extends LimitBase N r O where
  sq : Squares N r
  successors : Successors N r
  tr : t ∈ r
  kr : k ∈ r
  inf : Infinite N t
  jump : Next N t k
  pow : PowerSize N t k
  labels : Below N (cards N r) t

theorem threshold (d : LimitBase N r O) (sq : Squares N r) (s : Successors N r)
    (od : OrdinalSet D) (sc : Scale N D L V) (ar : ArithmeticPart N D V)
    (nf : ¬ Fixed N r) (ain : a ∈ r) : ∃ t k, Cut N r O t k ∧ a ∈ t := by
  obtain ⟨b,br,_,i⟩ := small_cards d nf
  obtain ⟨m,mr,am,bm⟩ := bounded_pair d ain br
  obtain ⟨t,tr,mt,it,k,kr,j,p⟩ := gch_cut d s od sc ar mr
  have W := d.space
  have o := d.sing.1.1.1
  have bt := o.2.1 _ tr _ mt _ bm
  have l := compose_injections W (cards_mem W d.rm) (W.down d.rm br) (W.down d.rm tr) i
    (identity_below W (W.down d.rm br) (o.2.1 _ tr _ bt))
  exact ⟨t,k,⟨d,sq,s,tr,kr,it,j,p,l⟩,o.2.1 _ tr _ mt _ am⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.PaletteBound
end
