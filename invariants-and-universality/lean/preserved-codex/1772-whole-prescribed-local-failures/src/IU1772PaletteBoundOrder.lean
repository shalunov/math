import IU1772AccumulationProduct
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


theorem covers_cut (o : OrdinalSet r) (sub : A ⊆ r) (good : CorrectBefore A f r)
    (ir : i ∈ r) (z : x ∈ A) (out : ∀ j ∈ i, pair j x ∉ f) :
    AboveEarlier A f i x := by
  intro j ji
  revert ji
  induction j using ZFSet.inductionOn with
  | _ j ih =>
    intro ji y ya e
    have jr := o.1 _ ir _ ji
    rcases o.2.2 _ (sub ya) _ (sub z) with k|k|k
    · exact k
    · exact (out j ji (k ▸ e)).elim
    apply (((good j jr y ya).mp e).2 _ k z).elim
    intro a aj w wa h
    exact ih _ aj (o.2.1 _ ir _ ji _ aj) _ wa h

theorem ranks_full (d : LimitBase N r O) (am : A ∈ N) (sub : A ⊆ r)
    (large : ¬ SmallIn N r A) (fm : f ∈ N) (fs : f ⊆ prod r A)
    (good : CorrectBefore A f r) : IsFunc r A f := by
  have W := d.space
  have o := d.sing.1.1.1
  refine ⟨fun _ h => fs h,?_⟩
  intro i
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    intro ir
    have im := W.down d.rm ir
    have ex : ∃ x ∈ r, x ∈ A ∧ ∀ j ∈ i, pair j x ∉ f := by
      by_contra! no
      apply large
      refine ⟨i,ir,o.sub ir,section_below W (d.ac _ im) am (inter_mem W fm (W.prod im am))
        ⟨⟨fun _ k => (mem_inter.mp k).2,?_⟩,?_⟩⟩
      · intro j ji
        obtain ⟨w,k,_⟩ := ih j ji (o.1 _ ir _ ji)
        exact ⟨_,mem_inter.mpr ⟨k,pair_mem_prod.mpr ⟨ji,(pair_mem_prod.mp (fs k)).2⟩⟩,
          fun _ l => ranks_unique o sub good fs (mem_inter.mp l).1 k⟩
      intro x xa
      obtain ⟨j,ji,k⟩ := no _ (sub xa) xa
      exact ⟨j,ji,mem_inter.mpr ⟨k,pair_mem_prod.mpr ⟨ji,xa⟩⟩⟩
    obtain ⟨x,⟨_,⟨xa,out⟩,least⟩,_⟩ := o.least ex
    have p : LeastNext A f i x := by
      refine ⟨covers_cut o sub good ir xa out,?_⟩
      intro y yx ya u
      exact least y yx ⟨ya,fun j ji e => mem_asymm (u j ji y ya e) (u j ji y ya e)⟩
    have e := (good _ ir _ xa).mpr p
    exact ⟨x,e,fun _ h => ranks_unique o sub good fs h e⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.PaletteBound
end
