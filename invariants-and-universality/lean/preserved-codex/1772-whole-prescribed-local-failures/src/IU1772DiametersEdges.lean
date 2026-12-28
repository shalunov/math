import IU1772DiametersLadder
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


abbrev graph (r C F : ZFSet.{u}) := fan (points r C) C (ladder r C F)
variable (d : Palette N r O C H F)
include d

theorem ladder_slice (hc : c ∈ C) (br : b ∈ r) (e : pair c b ∈ F) :
    payload (points r C) (ladder r C F) c = slice ∅ b := by
  ext x
  constructor
  · intro h
    obtain ⟨_,_,t,_,p,j,jt,k⟩ := rel_pair.mp (payload_iff.mp h).2
    exact slice_iff.mpr ⟨_,(d.fn.2 _ hc).unique p e ▸ jt,k⟩
  intro h
  obtain ⟨j,jb,rfl⟩ := slice_iff.mp h
  have w := left_point C (d.sing.1.1.1.1 _ br _ jb)
  exact payload_iff.mpr ⟨w,rel_pair.mpr ⟨hc,w,_,br,e,_,jb,rfl⟩⟩

theorem ladder_star : Star N r O C H F (points r C) (ladder r C F) := by
  obtain ⟨_,m,i,_⟩ := point_count d
  refine ⟨d,point_mem d,ladder_mem d,⟨_,m,i⟩,ladder_layout d,?_⟩
  intro c hc b br e
  rw [ladder_slice d hc br e]
  exact slice_eq d.space (empty_mem d.space d.rm) (d.space.down d.rm br)

theorem row_iff (hc : c ∈ C) (br : b ∈ r) (e : pair c b ∈ F) :
    pair c (pair ∅ x) ∈ ladder r C F ↔ x ∈ b := by
  constructor
  · intro q
    obtain ⟨_,_,t,_,p,j,h,k⟩ := rel_pair.mp q
    rw [(pair_inj.mp k).2,← (d.fn.2 _ hc).unique p e]
    exact h
  intro k
  exact rel_pair.mpr ⟨hc,left_point _ (d.sing.1.1.1.1 _ br _ k),_,br,e,_,k,rfl⟩

theorem root_row (hc : c ∈ C) : pair c (pair ∅ ∅) ∈ ladder r C F := by
  obtain ⟨b,e,_⟩ := d.fn.2 _ hc
  exact (row_iff d hc (pair_mem_prod.mp (d.fn.1 e)).2 e).mpr
    (digits_sub d.digits (d.inf _ _ e) (d.digits.mem 0))

theorem cross (h : pair x y ∈ graph r C F) : Tip C x ↔ ¬Tip C y := by
  rcases (rel_pair.mp h).2.2 with ⟨i,k,p,q⟩|⟨i,k,p,q⟩
  · exact iff_of_true ⟨i,k,p⟩ ((ladder_layout d).side i k _ q).2
  exact iff_of_false ((ladder_layout d).side i k _ q).2 (fun no => no ⟨i,k,p⟩)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Diameters
end
