import IU1772DiametersEdges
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


variable (d : Palette N r O C H F)
include d

theorem shared (u : x ∈ r) (v : y ∈ r) :
    ∃ z ∈ points r C, pair z (pair ∅ x) ∈ graph r C F ∧ pair z (pair ∅ y) ∈ graph r C F := by
  obtain ⟨a,ar,p,q⟩ := bounded_pair d.toLimitBase u v
  obtain ⟨c,hc,b,br,k,ab,_⟩ := d.diagonal _ ar
  have o := d.sing.1.1.1
  have a := ladder_layout d
  exact ⟨_,a.tip _ hc,(fan_edge a hc).mpr ((row_iff d hc br k).mpr (o.2.1 _ br _ ab _ p)),
    (fan_edge a hc).mpr ((row_iff d hc br k).mpr (o.2.1 _ br _ ab _ q))⟩

theorem connected (hx : x ∈ points r C) (hy : y ∈ points r C) :
    Three (points r C) (graph r C F) x y := by
  have a := ladder_layout d
  have rev {u v} (p : u ∈ points r C) (q : v ∈ points r C) :=
    ((fan_simple a).2 _ p).2 _ q
  have root := left_point C (zr d)
  have hit {c} (h : c ∈ C) : pair (pair C c) (pair ∅ ∅) ∈ graph r C F :=
    (fan_edge a h).mpr (root_row d h)
  rcases mem_union.mp hx with l|l <;> rcases mem_union.mp hy with k|k
  · obtain ⟨i,u,rfl⟩ := slice_iff.mp l
    obtain ⟨j,v,rfl⟩ := slice_iff.mp k
    obtain ⟨z,hz,p,q⟩ := shared d u v
    exact .inl (.inr (.inr ⟨_,hz,(rev hz hx).mp p,q⟩))
  · obtain ⟨i,u,rfl⟩ := slice_iff.mp l
    obtain ⟨j,v,rfl⟩ := slice_iff.mp k
    obtain ⟨z,hz,p,q⟩ := shared d u (zr d)
    exact .inr ⟨_,hz,_,root,(rev hz hx).mp p,q,(rev hy root).mp (hit v)⟩
  · obtain ⟨i,u,rfl⟩ := slice_iff.mp l
    obtain ⟨j,v,rfl⟩ := slice_iff.mp k
    obtain ⟨z,hz,p,q⟩ := shared d (zr d) v
    exact .inr ⟨_,root,_,hz,hit u,(rev hz root).mp p,q⟩
  obtain ⟨i,u,rfl⟩ := slice_iff.mp l
  obtain ⟨j,v,rfl⟩ := slice_iff.mp k
  exact .inl (.inr (.inr ⟨_,root,hit u,(rev hy root).mp (hit v)⟩))

theorem far :
    ∃ x ∈ points r C, ∃ y ∈ points r C, ¬ Relative.Two (points r C) (graph r C F) x y := by
  obtain ⟨c,hc,b,br,k,_⟩ := d.diagonal _ (zr d)
  have t : Tip C (pair C c) := ⟨_,hc,rfl⟩
  refine ⟨_,right_point r hc,_,left_point C br,?_⟩
  rintro (e|e|⟨_,_,l,m⟩)
  · exact left_side d b (e ▸ t)
  · have bb := (row_iff d hc br k).mp ((fan_edge (ladder_layout d) hc).mp e)
    exact mem_asymm bb bb
  exact (cross d l).mp t ((cross d m).mpr (left_side d b))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Diameters
end
