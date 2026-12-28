import IU1772BadgesProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Address
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}

def grid (N r k a : ZFSet.{u}) := pairSep (fun j i => i ∈ j) (bands N r k ∩ a) r

theorem grid_iff : pair j i ∈ grid N r k a ↔ (j ∈ bands N r k ∧ j ∈ a) ∧ i ∈ r ∧ i ∈ j := by
  rw [grid,rel_pair,mem_inter]

variable (d : Atlas N r O t k Δ T U I)
include d

theorem small_bands (dc : OpenBand N r O t k c) : SmallIn N c (bands N r k) := by
  refine small_sub d.space (cmem dc) (degrees_small d dc) (bands_mem d.toCut) ?_
  intro b h
  obtain ⟨_,w⟩ := (bands_iff d.sing.1.1.1).mp h
  exact mem_union.mpr (.inl (card_iff.mpr ⟨w.1,next_inf w.2.1 w.2.2.2⟩))

theorem grid_short (w : Band N r k a b) (l : ChoiceAt Δ T a b c) :
    grid N r k a ∈ Short N c (prod b b) := by
  have W := d.space
  have o := d.sing.1.1.1
  have dc := (level_band d w l).2
  have cm := cmem dc
  have a' := w.2.2.2.1
  have ar := o.1 _ w.1 _ a'
  have am := W.down d.rm ar
  have im := inter_mem W (bands_mem d.toCut) am
  have sm := small_sub W cm (small_bands d dc) im (fun _ k => (mem_inter.mp k).1)
  have v := two am cm
  have gm : grid N r k a ∈ N := relation W im d.rm v _ (Test.mem Slot.new Slot.new.up)
  have rm := relation W im gm v (fun j x => inBand x j)
    (inBandTest W Slot.new Slot.new.up)
  refine short_iff.mpr ⟨?_,gm,?_⟩
  · intro z h
    obtain ⟨j,k,i,_,rfl,e⟩ := mem_pairSep.mp h
    have jb := o.2.1 _ w.1 _ a' _ (mem_inter.mp k).2
    exact pair_mem_prod.mpr ⟨jb,o.2.1 _ w.1 _ jb _ e⟩
  refine small_sub W cm (sum_rows dc im sm gm rm ?_) gm ?_
  · intro j h
    have jm := W.down im h
    have ja := (mem_inter.mp h).2
    have jc : j ∈ c := by
      rcases (d.covered _ _ _ w l).pick with e|e
      · exact e.symm ▸ ja
      exact e.symm ▸ o.2.1 _ w.1 _ a' _ ja
    have pm := payload_mem' W gm rm jm
    have q := relation W pm jm (two jm gm) (fun x i => x = pair j i)
      (Test.pairIs W (parameter (two jm gm) 0).up.up Slot.new Slot.new.up)
    refine ⟨j,jc,o.sub (o.1 _ ar _ ja),thin_relation W pm (d.ac _ jm) q ?_
      (fun _ _ _ u v => (rel_pair.mp u).2.2.trans (rel_pair.mp v).2.2.symm)⟩
    intro x e
    obtain ⟨_,_,u,i,rfl,t⟩ := rel_pair.mp (payload_iff.mp e).2
    subst u
    have ij := (grid_iff.mp (payload_iff.mp e).1).2.2
    exact ⟨_,ij,rel_pair.mpr ⟨e,ij,rfl⟩⟩
  intro x e
  obtain ⟨j,h,i,_,rfl,_⟩ := mem_pairSep.mp e
  exact collect_iff.mpr ⟨e,_,h,rel_pair.mpr ⟨h,e,inBand_iff.mpr rfl⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Address
end
