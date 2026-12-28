import IU1772FiltrationPicture
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Filtration
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


theorem restrict_to (W : Space N) (bm : b ∈ N) (un : Universal N b H)
    (xm : X ∈ N) (dm : D ∈ N) (s : Simple r D) (sub : X ⊆ r) (l : Below N X b) :
    ∃ f ∈ N, Relative.Induced N X D b H f := by
  have simple : Simple X (part X X D) := by
    refine ⟨fun _ h => mem_prod.mp (mem_inter.mp h).2,?_⟩
    intro x h
    refine ⟨fun e => (s.2 _ (sub h)).1 (part_pair.mp e).1,?_⟩
    intro y g
    exact ⟨fun e => part_pair.mpr ⟨((s.2 _ (sub h)).2 _ (sub g)).mp (part_pair.mp e).1,g,h⟩,
      fun e => part_pair.mpr ⟨((s.2 _ (sub h)).2 _ (sub g)).mpr (part_pair.mp e).1,h,g⟩⟩
  obtain ⟨f,m,j,h⟩ := arbitrary W bm un xm (inter_mem W dm (W.prod xm xm)) ⟨simple,l⟩
  refine ⟨_,m,j,?_⟩
  intro x hx y hy i hi k hk a c
  exact Iff.trans ⟨fun e => part_pair.mpr ⟨e,hx,hy⟩,fun e => (part_pair.mp e).1⟩
    (h _ hx _ hy _ hi _ hk a c)

variable (d : Atlas N r O t k Δ T U I)
include d
variable (fl : Flow N r O k D A F)
include fl

theorem embed_stage (py : Pow N (prod r r) Y) (w : b ∈ bands N r k) :
    ∃ z ∈ prod r Y, StagePicture N r O k D A U b z := by
  have W := d.space
  have o := d.sing.1.1.1
  have tr : Transitive N := fun _ h _ l => W.down h l
  obtain ⟨a,v⟩ := (bands_iff o).mp w
  obtain ⟨c,l⟩ := choice_exists Δ T a b
  have rf := d.covered _ _ _ v l
  have br := v.1
  have ar := o.1 _ br _ rf.ab.1
  have am := W.down d.rm ar
  have bm := W.down d.rm br
  obtain ⟨H,h⟩ := d.localGraphs.has _ w
  have hm := (field_mem tr (W.down d.localGraphs.um h)).2
  have m := tier_mem W d.rm d.om fl.nums.am bm
  have sb := tier_size d.toLimitBase fl.nums br rf.top.inf rf.top.sq
  have sub : tier N r O A b ⊆ r := fun _ e => ((tier_iff W d.rm d.digits).mp e).1
  obtain ⟨f,fm,g⟩ := restrict_to W bm (d.localGraphs.reads _ _ h) m fl.dm fl.simp sub sb
  have fy := (py.2 _).mpr ⟨fm,fun _ e => sub_product sub (o.1 _ br) (g.1.1.1 e)⟩
  have m' := tier_mem W d.rm d.om fl.nums.am am
  have sa := tier_size d.toLimitBase fl.nums ar rf.base (d.sq _ ar rf.base)
  obtain ⟨j,jb,keep⟩ := press W bm (d.ac _ bm) rf.top.reg.1.1 rf.top.reg.2 ⟨_,rf.ab.1⟩
    m' ⟨a,rf.ab.1,rf.base.1.1,sa⟩ fm (fun _ _ _ _ _ _ => single_value g.1.1)
  exact ⟨pair j f,pair_mem_prod.mpr ⟨o.1 _ br _ jb,fy⟩,field_pair.mpr
    ⟨jb,⟨_,hm,h,g⟩,_,ar,v,fun _ _ h _ k => keep _ h _ k⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Filtration
end
