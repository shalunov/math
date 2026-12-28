import IU1772SproutsInk
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


variable (d : Stock N r O t k Y Z) (mkp : Marking N r O t D F P U A H K)
include mkp

theorem label_exact (c : pair X f ∈ U) (l : pair x i ∈ f) (e : pair x (pair b g) ∈ A)
    (z : pair i a ∈ labels N r t A f) : a = b ∧ t ∈ a := by
  obtain ⟨_,_,ta,y,_,j,h,_,q⟩ := rel_pair.mp z
  have eq := (mkp.chart.maps _ _ c).2 _ _ _ j l
  subst y
  exact ⟨(pair_inj.mp (mkp.nums.unique _ _ _ q e)).1,ta⟩

include d in
theorem high_state (c : pair X f ∈ U) (l : pair x i ∈ f) (e : pair x (pair b g) ∈ A)
    (xr : x ∈ r) (br : b ∈ r) (tb : t ∈ b) :
    Large N k r (labels N r t A f) i b := by
  obtain ⟨v,h⟩ := high_label d.toCut mkp.nums br e tb
  have it := (pair_mem_prod.mp ((mkp.chart.maps _ _ c).1.1 l)).2
  exact ⟨(card_iff.mp v).2,fun _ k => h k,
    rel_pair.mpr ⟨it,br,tb,x,xr,l,g,count_entry d.space mkp.nums e,e⟩,
    fun _ _ z => (label_exact mkp c l e z).1⟩

theorem sharing (pr : pair y x ∈ P) (ne : x ≠ y) (lt : Light N r D t x) :
    patch N O r (pieces N r t D P) x = patch N O r (pieces N r t D P) y := by
  obtain ⟨yr,xr⟩ := pair_mem_prod.mp (mkp.pf.1 pr)
  have w := ((mkp.back _ _ pr).resolve_left (fun k => ne k.2.symm)).1
  exact same_patch mkp.space mkp.digits mkp.rm (pieces_simple mkp.toParents)
    (rel_pair.mpr ⟨xr,yr,((mkp.simple.2 _ yr).2 _ xr).mp w,.inl ⟨pr,lt⟩⟩)

theorem neighbor_slot (pr : pair y x ∈ P) (ne : x ≠ y) (lt : Light N r D t x)
    (c : pair (patch N O r (pieces N r t D P) x) f ∈ U) (u : pair y z ∈ H) :
    ∃ j ∈ t, pair y j ∈ f ∧ z = tint N r t P A f j := by
  obtain ⟨g,_,q,j,jt,l,rfl⟩ := mkp.read _ _ u
  rw [sharing mkp pr ne lt] at c
  have e := mkp.chart.unique _ _ _ q c
  subst g
  exact ⟨_,jt,l,rfl⟩

theorem low_direction (pr : pair y x ∈ P) (ne : x ≠ y) (lt : Light N r D t x)
    (c : pair (patch N O r (pieces N r t D P) x) f ∈ U)
    (l : pair x i ∈ f) (u : pair y z ∈ H) :
    ∃ j ∈ N, pair i j ∈ links r t P f ∧ z = tint N r t P A f j := by
  obtain ⟨j,jt,v,q⟩ := neighbor_slot mkp pr ne lt c u
  obtain ⟨yr,xr⟩ := pair_mem_prod.mp (mkp.pf.1 pr)
  have it := (pair_mem_prod.mp ((mkp.chart.maps _ _ c).1.1 l)).2
  have tr : Transitive N := fun _ h _ g => mkp.space.down h g
  have fm := (field_mem tr (mkp.space.down mkp.chart.um c)).2
  exact ⟨j,(field_mem tr (mkp.space.down fm v)).2,
    rel_pair.mpr ⟨it,jt,x,xr,y,yr,l,v,ne,pr⟩,q⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
end
