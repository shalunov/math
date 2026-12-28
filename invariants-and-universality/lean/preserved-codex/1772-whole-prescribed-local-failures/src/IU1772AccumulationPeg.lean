import IU1772BlocksProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Accumulation
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Plays (N r C F A H f : ZFSet.{u}) :=
  SameDegree N (arena r C F) (ties r C F A) r H f

variable (d : Challenges N r O C F H A)
include d

theorem peg_light (s : Plays N r C F A H f)
    (hi : i ∈ bits) (k : pair c t ∈ F) (e : pair (peg i C c) x ∈ f) (tb : t ⊆ b)
    (br : b ∈ r) : Light N r H b x := by
  have W := d.space
  have l : SameDegree N (arena r C F) (ties r C F A) r H f := s
  have xr := (pair_mem_prod.mp (l.1.1.1.1 e)).2
  obtain ⟨hc,tr⟩ := pair_mem_prod.mp (d.fn.1 k)
  have p := payload_mem' W (arena_mem d) (ties_mem d) (W.down (arena_mem d) (peg_mem d hi hc))
  have m := W.down d.rm tr
  have bm := W.down d.rm br
  have u := Blocks.bound d hi k (.inl rfl) (tip_node d hc)
  have q := payload_mem' W d.rm d.hm (W.down d.rm xr)
  exact ⟨_,q,Padding.neighbors,compose_injections W q p bm (size_down l e)
    (compose_injections W p m bm u (identity_below W m tb))⟩

theorem hop (s : Plays N r C F A H f)
    (hi : i ∈ bits) (k : pair c t ∈ F) (e : pair (peg i C c) x ∈ f) (tb : t ⊆ b)
    (br : b ∈ r) (v : pair z y ∈ f) (a : pair (peg i C c) z ∈ ties r C F A) :
    pair x y ∈ lanes N r H b := by
  have l : SameDegree N (arena r C F) (ties r C F A) r H f := s
  obtain ⟨u,xr⟩ := pair_mem_prod.mp (l.1.1.1.1 e)
  obtain ⟨w,yr⟩ := pair_mem_prod.mp (l.1.1.1.1 v)
  exact rel_pair.mpr ⟨xr,yr,peg_light d s hi k e tb br,
    .inr ((l.1.2 _ u _ w _ xr _ yr e v).mp a)⟩

theorem peg_edge (k : pair c b ∈ F) (hi : i ∈ bits) (hj : j ∈ bits) (n : i ≠ j)
    (a : z ∈ C) : pair (peg i C c) (peg j C z) ∈ ties r C F A :=
  doubled_pair.mpr ⟨⟨hi,tip_node d (pair_mem_prod.mp (d.fn.1 k)).1⟩,⟨hj,tip_node d a⟩,n,
    anchor_link d k (tip_node d a) (anchor_bound d k a)⟩

theorem chip_edge (k : pair c b ∈ F) (hi : i ∈ bits) (hj : j ∈ bits) (n : i ≠ j)
    (a : z ∈ b) : pair (peg i C c) (chip j c z) ∈ ties r C F A := by
  have hc := (pair_mem_prod.mp (d.fn.1 k)).1
  have cb := (d.size _ _ k).1
  have u := (d.size _ _ k).2.1.1.1.1 _ cb _ hc
  exact doubled_pair.mpr ⟨⟨hi,tip_node d hc⟩,⟨hj,cell d k a⟩,n,
    anchor_link d k (cell d k a) (pair_mem_prod.mpr ⟨u,a⟩)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Accumulation
end
