import IU1772BlocksDouble
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem bip (x' : x ∈ twins U) (y' : y ∈ twins U) (h : pair x y ∈ doubled U E) :
    x ∈ slice (num 0) U ↔ y ∉ slice (num 0) U := by
  obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod.mp x'
  obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp y'
  have k := bit_flip hi hj (doubled_pair.mp h).2.2.1
  simpa only [BranchesFixed.slice,pair_mem_prod,hx,hy,and_true,mem_singleton] using k

theorem three_paths (rev : ∀ x y, pair x y ∈ E → pair y x ∈ E)
    (sh : ∀ x ∈ U, ∀ y ∈ U, ∃ z ∈ U, pair z x ∈ E ∧ pair z y ∈ E)
    (x' : x ∈ twins U) (y' : y ∈ twins U) : Three (twins U) (doubled U E) x y := by
  obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod.mp x'
  obtain ⟨j,hj,y,hy,rfl⟩ := mem_prod.mp y'
  by_cases k : i = j
  · subst j
    obtain ⟨j,hj,n⟩ := other_bit hi
    obtain ⟨z,hz,p,q⟩ := sh x hx y hy
    have m := And.intro hj hz
    exact .inl (.inr (.inr ⟨_,pair_mem_prod.mpr m,
      doubled_pair.mpr ⟨⟨hi,hx⟩,m,n,rev _ _ p⟩,doubled_pair.mpr ⟨m,⟨hi,hy⟩,Ne.symm n,q⟩⟩))
  obtain ⟨z,hz,p,_⟩ := sh x hx x hx
  obtain ⟨w,hw,q,t⟩ := sh z hz y hy
  have u := And.intro hj hz
  have v := And.intro hi hw
  exact .inr ⟨_,pair_mem_prod.mpr u,_,pair_mem_prod.mpr v,
    doubled_pair.mpr ⟨⟨hi,hx⟩,u,k,rev _ _ p⟩,
    doubled_pair.mpr ⟨u,v,Ne.symm k,rev _ _ q⟩,
    doubled_pair.mpr ⟨v,⟨hj,hy⟩,k,t⟩⟩

theorem opposite (hx : x ∈ U) (no : pair x x ∉ E) :
    ∃ v ∈ twins U, ∃ w ∈ twins U, ¬ Relative.Two (twins U) (doubled U E) v w := by
  refine ⟨_,pair_mem_prod.mpr ⟨b0,hx⟩,_,pair_mem_prod.mpr ⟨b1,hx⟩,?_⟩
  rintro (eq|e|⟨z,hz,p,q⟩)
  · exact b01 (pair_inj.mp eq).1
  · exact no (doubled_pair.mp e).2.2.2
  obtain ⟨i,hi,w,_,rfl⟩ := mem_prod.mp hz
  rcases bit_cases hi with rfl|rfl
  · exact (doubled_pair.mp p).2.2.1 rfl
  exact (doubled_pair.mp q).2.2.1 rfl
end MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
end
