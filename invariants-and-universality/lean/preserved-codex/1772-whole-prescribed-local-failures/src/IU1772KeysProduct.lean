import IU1772KeysCopies
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Keys
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

variable (d : Atlas N r O t k Δ T U I)
include d
variable (cv : Canvas N r k X H)
include cv

theorem copies_mem (ym : Y ∈ N) : copies N r k Δ T X Y ∈ N := by
  have W := d.space
  have v := (((two d.tau cv.xm).cons d.index).cons (km d.toCut)).cons d.rm
  exact relation W (bands_mem d.toCut) (W.prod (W.prod cv.xm ym) d.rm) v _
    (qualTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up (parameter v 3).up.up (parameter v 4).up.up Slot.new.up Slot.new)

omit cv in
theorem copy_make (py : Pow N X Y) (w : CutAt N r k Δ T b c)
    (h : x ∈ X) (vr : v ∈ r) (p : Info N x b v) (s₀ : s ∈ stock N X b c) (ib : i ∈ b) :
    copy b x s i ∈ copies N r k Δ T X Y := by
  obtain ⟨a,_,t,l⟩ := id w
  have sy := (py.2 _).mpr ⟨(short_iff.mp s₀).2.1,fun _ g => (mem_sep.mp ((short_iff.mp s₀).1 g)).1⟩
  exact rel_pair.mpr ⟨(bands_iff d.sing.1.1.1).mpr ⟨_,t⟩,pair_mem_prod.mpr
    ⟨pair_mem_prod.mpr ⟨h,sy⟩,d.sing.1.1.1.1 _ t.1 _ ib⟩,
    x,h,s,d.space.down py.1 sy,i,ib,rfl,⟨v,vr,p⟩,c,(level_band d t l).2.cr,w,s₀⟩

theorem copy_counts (py : Pow N X Y) : Counted N r k (copies N r k Δ T X Y) := by
  have W := d.space
  have xm := copies_mem d cv py.1
  have bm := bands_mem d.toCut
  refine ⟨xm,?_,?_⟩
  · intro x h
    obtain ⟨b,bb,y,_,rfl,_⟩ := mem_pairSep.mp h
    exact ⟨b,bb,y,rfl⟩
  intro b bb
  obtain ⟨c,_,w⟩ := cuts d bb
  obtain ⟨a,_,l,o⟩ := id w
  have im := W.down bm bb
  have t := (d.covered _ _ _ l o).top
  have e := (key_size d cv w).prod W im t.sq
    (show Fits N b b from ⟨im,identity_below W im fun _ h => h⟩)
  have v := two xm bm
  have pm := payload_mem' W xm (relation W bm xm v (fun b x => inBand x b)
    (inBandTest W Slot.new Slot.new.up)) im
  refine compose_injections W pm e.1 im (second_bound W pm (d.ac _ e.1) ?_ ?_) e.2
  · intro u h
    obtain ⟨m,g⟩ := payload_iff.mp h
    obtain ⟨i,x,s,j,rfl⟩ := copy_view m
    have eq := inBand_iff.mp (rel_pair.mp g).2.2
    subst i
    obtain ⟨_,hx,_,jb,⟨v,_,p⟩,c',_,w',s'⟩ := copy_data m
    have eq := cut_one w' w
    subst c'
    exact ⟨_,im,_,pair_mem_prod.mpr ⟨key_iff.mpr
      ⟨(info_stack p hx).mpr (fun _ h => h),s'⟩,jb⟩,rfl⟩
  intro x y j h g
  exact (inBand_iff.mp (rel_pair.mp (payload_iff.mp h).2).2.2).trans
    (inBand_iff.mp (rel_pair.mp (payload_iff.mp g).2).2.2).symm

end MixedBV.Ground.Relative.Native.Signed.Fusion.Keys
end
