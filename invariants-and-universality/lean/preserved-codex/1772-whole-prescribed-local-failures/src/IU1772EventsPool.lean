import IU1772PatchesProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Events
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def states (t Y Z : ZFSet.{u}) := prod t (prod Y Z)
def tokens (m t Y Z : ZFSet.{u}) := prod m (states t Y Z)
def pool (O r t Y Z : ZFSet.{u}) := prod (prod O r) (tokens r t Y Z)
def state (i A B : ZFSet.{u}) := pair i (pair A B)

structure Stock (N r O t k Y Z : ZFSet.{u}) : Prop extends PaletteBound.Cut N r O t k where
  py : Pow N (prod t t) Y
  pz : Pow N (prod t (cards N r)) Z

theorem stock (d : PaletteBound.Cut N r O t k) : ∃ Y Z, Stock N r O t k Y Z := by
  have W := d.space
  obtain ⟨Y,y⟩ := W.power (W.prod (tm d) (tm d))
  obtain ⟨Z,z⟩ := W.power (W.prod (tm d) (cards_mem W d.rm))
  exact ⟨Y,Z,d,y,z⟩

theorem pool_iff : pack n p m s ∈ pool O r t Y Z ↔
    (n ∈ O ∧ p ∈ r) ∧ (m ∈ r ∧ s ∈ states t Y Z) := by
  simp only [pack,pool,tokens,pair_mem_prod]

theorem pool_view (h : x ∈ pool O r t Y Z) :
    ∃ n ∈ O, ∃ p ∈ r, ∃ m ∈ r, ∃ s ∈ states t Y Z, x = pack n p m s := by
  obtain ⟨u,k,v,w,rfl⟩ := mem_prod.mp h
  obtain ⟨n,a,p,b,rfl⟩ := mem_prod.mp k
  obtain ⟨m,c,s,l,rfl⟩ := mem_prod.mp w
  exact ⟨_,a,_,b,_,c,_,l,rfl⟩

theorem state_iff : state i A B ∈ states t Y Z ↔ i ∈ t ∧ A ∈ Y ∧ B ∈ Z := by
  simp only [state,states,pair_mem_prod]

theorem state_view (h : s ∈ states t Y Z) :
    ∃ i ∈ t, ∃ A ∈ Y, ∃ B ∈ Z, s = state i A B := by
  obtain ⟨i,l,v,k,rfl⟩ := mem_prod.mp h
  obtain ⟨A,a,B,b,rfl⟩ := mem_prod.mp k
  exact ⟨_,l,_,a,_,b,rfl⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Events
end
