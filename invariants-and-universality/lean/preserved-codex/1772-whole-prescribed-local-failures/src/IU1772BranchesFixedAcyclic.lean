import IU1772BranchesFixedTree
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem tree_acyclic (d : Palette N r O C H F) :
    Acyclic N (prod r r) (fan (prod r r) C (treeRows r C F)) := by
  have s := tree_star d
  have l := s.layout
  intro T _ _ nv _
  by_contra! bad
  have center (x) (h : x ∈ T) (a : ¬ Tip C x) : x = pair C C := by
    by_contra ne
    obtain ⟨y,_,z,_,e,k,no⟩ := bad x h
    obtain ⟨c,_,rfl,t⟩ := (leaf_edge l a).mp e
    obtain ⟨b,_,rfl,u⟩ := (leaf_edge l a).mp k
    obtain ⟨_,_,_,i,_,p⟩ := ((rel_pair.mp t).2.2).resolve_left ne
    obtain ⟨_,_,_,j,_,q⟩ := ((rel_pair.mp u).2.2).resolve_left ne
    exact no (congrArg (pair C) (pair_inj.mp (p.symm.trans q)).1)
  have no_tip (x) (h : x ∈ T) : ¬ Tip C x := by
    rintro ⟨c,hc,rfl⟩
    obtain ⟨y,hy,z,hz,e,k,no⟩ := bad _ h
    exact no ((center y hy (l.side _ hc _ ((fan_edge l hc).mp e)).2).trans
      (center z hz (l.side _ hc _ ((fan_edge l hc).mp k)).2).symm)
  obtain ⟨x,hx,_⟩ := nv
  obtain ⟨y,hy,_,_,e,_⟩ := bad x hx
  obtain ⟨c,hc,k,_⟩ := (leaf_edge l (no_tip x hx)).mp e
  exact no_tip _ hy ⟨_,hc,k⟩

theorem tree_witness (d : Palette N r O C H F) :
    ∃ X ∈ N, ∃ D ∈ N, ForestGraph N r X D ∧ ¬∃ f ∈ N, SameDegree N X D r H f := by
  have s := tree_star d
  have u := pair_mem_prod.mpr (And.intro d.cr d.cr)
  exact ⟨_,s.xm,_,star_mem s,⟨star_low s,tree_acyclic d⟩,
    star_missed s u root_not_tip (fun _ hc => rel_pair.mpr ⟨hc,u,.inl rfl⟩)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
end
