import IU1772BlocksNodes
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


def Place (C c b x : ZFSet.{u}) := x = pair C c ∨ x ∈ slice c b

theorem non_tip (hc : c ∈ C) {j : ZFSet.{u}} : ¬ Tip C (pair c j) := by
  rintro ⟨_,_,e⟩
  have k : C ∈ C := (pair_inj.mp e).1 ▸ hc
  exact mem_asymm k k

variable (d : Challenges N r O C F H A)
include d

theorem cm : C ∈ N := d.space.down d.rm d.cr

theorem nm : nodes r C F ∈ N := nodes_mem d.space d.rm (cm d) d.fm
theorem lm : link r C F A ∈ N := link_mem d.space d.rm (cm d) d.fm d.am

theorem tip_node (hc : c ∈ C) : pair C c ∈ nodes r C F :=
  mem_sep.mpr ⟨pair_mem_prod.mpr ⟨d.cr,d.sing.1.1.1.1 _ d.cr _ hc⟩,.inl ⟨_,hc,rfl⟩⟩

theorem cell (h : pair c b ∈ F) (k : j ∈ b) : pair c j ∈ nodes r C F := by
  obtain ⟨hc,br⟩ := pair_mem_prod.mp (d.fn.1 h)
  have o := d.sing.1.1.1
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨o.1 _ d.cr _ hc,o.1 _ br _ k⟩,
    .inr ⟨_,hc,_,br,h,slice_iff.mpr ⟨_,k,rfl⟩⟩⟩

theorem locate (h : x ∈ nodes r C F) :
    ∃ c ∈ C, ∃ b ∈ r, pair c b ∈ F ∧ Place C c b x := by
  rcases (mem_sep.mp h).2 with ⟨c,hc,e⟩|⟨c,hc,b,br,e,k⟩
  · obtain ⟨b,p,_⟩ := d.fn.2 _ hc
    exact ⟨_,hc,_,(pair_mem_prod.mp (d.fn.1 p)).2,p,.inl e⟩
  exact ⟨_,hc,_,br,e,.inr k⟩

theorem anchor_bound (h : pair c b ∈ F) (ki : i ∈ C) : pair C i ∈ prod b b := by
  have cb := (d.size _ _ h).1
  exact pair_mem_prod.mpr ⟨cb,(d.size _ _ h).2.1.1.1.1 _ cb _ ki⟩

theorem same_cell (h : pair c b ∈ F) (k : pair c D ∈ A) (u : i ∈ b) (v : j ∈ b) :
    pair (pair c i) (pair c j) ∈ link r C F A ↔ pair i j ∈ D := by
  have hc := (pair_mem_prod.mp (d.fn.1 h)).1
  constructor
  · intro m
    rcases (rel_pair.mp m).2.2 with ⟨l,lC,_,_,_,e,_⟩|⟨l,lC,_,_,_,e,_⟩|⟨l,_,T,p,z,w,e,f,q⟩
    · exact (non_tip hc ⟨_,lC,e⟩).elim
    · exact (non_tip hc ⟨_,lC,e⟩).elim
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    have jw := (pair_inj.mp f).2
    rw [jw,d.uniq _ _ _ k p]
    exact q
  exact fun q => rel_pair.mpr ⟨cell d h u,cell d h v,.inr (.inr ⟨_,hc,_,k,i,j,rfl,rfl,q⟩)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
end
