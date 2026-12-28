import IU1772DiametersThree
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Diameters
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem exactly_three (d : Palette N r O C H F) :
    Diameter N (points r C) (graph r C F) := by
  have cm := d.space.down d.rm d.cr
  have e {x} : x ∈ slice C C ↔ Tip C x := slice_iff
  exact ⟨⟨_,slice_mem d.space cm cm,fun _ k => mem_union.mpr (.inr k),
    fun _ _ _ _ h => e.trans ((cross d h).trans (not_congr e.symm))⟩,fun _ a _ b => connected d a b,far d⟩

theorem bipartite_witness (d : Palette N r O C H F) :
    ∃ X ∈ N, ∃ D ∈ N, BipGuest N r X D ∧ ¬ ∃ f ∈ N, SameDegree N X D r H f := by
  have u := ladder_star d
  have l := star_low u
  exact ⟨_,point_mem d,_,star_mem u,⟨l.1.1,point_count d,l.2,exactly_three d⟩,
    star_missed u (left_point C (zr d)) (left_side d ∅) (fun _ h => root_row d h)⟩

theorem fixed_minima (d : LimitBase N r O) (sq : Squares N r) (fx : Fixed N r)
    (sm : s ∈ N) (rs : Next N r s) (power : PowerSize N r s) :
    Minimum N .bipartite r s ∧ Minimum N .valency r s ∧ Minimum N .forest r s := by
  have a : Hard N .bipartite r := by
    intro H hm _
    obtain ⟨C,F,t⟩ := choose_palette d sq fx hm
    exact bipartite_witness t
  obtain ⟨f,v⟩ := tree_minima d sq fx sm rs power
  exact ⟨(maximum_iff d sm rs power _).mpr (family_escape d _ (.inl rfl) a),v,f⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Diameters
end
