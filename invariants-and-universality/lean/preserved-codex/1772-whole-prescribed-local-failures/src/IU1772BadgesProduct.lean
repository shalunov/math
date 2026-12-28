import IU1772BadgesStack
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Badges
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}

theorem raw_counts (d : Atlas N r O t k Δ T U I) (py : Pow N (prod r r) Y) :
    Counted N r k (raws N r k Δ T (degrees N r O) Y) := by
  have W := d.space
  have m := raws_mem d py.1
  have bm := bands_mem d.toCut
  refine ⟨m,?_,?_⟩
  · intro x h
    obtain ⟨b,_,y,_,rfl,a,_,_,_,w,_⟩ := mem_pairSep.mp h
    exact ⟨_,(bands_iff d.sing.1.1.1).mpr ⟨a,w⟩,_,rfl⟩
  intro b h
  obtain ⟨a,w⟩ := (bands_iff d.sing.1.1.1).mp h
  obtain ⟨c,l⟩ := choice_exists Δ T a b
  have v := two d.rm m
  have im := W.down bm h
  have pm := payload_mem' W m (relation W bm m v (fun b x => inBand x b)
    (inBandTest W Slot.new Slot.new.up)) im
  have e := bin_size d w l
  have q := relation W pm e.1 (two im d.rm) (fun x y => x = pair b y)
    (Test.pairIs W (parameter (two im d.rm) 0).up.up Slot.new Slot.new.up)
  refine compose_injections W pm e.1 im (thin_relation W pm (d.ac _ e.1) q ?_ ?_) e.2
  · intro x hx
    obtain ⟨s,_,_,i,y,rfl,eq⟩ := (show x ∈ raws N r k Δ T (degrees N r O) Y ∧
      b ∈ bands N r k ∧ x ∈ raws N r k Δ T (degrees N r O) Y ∧ inBand x b from
      ⟨(payload_iff.mp hx).1,rel_pair.mp (payload_iff.mp hx).2⟩)
    subst i
    have z := (raw_iff d py w l).mp s
    exact ⟨_,z,rel_pair.mpr ⟨hx,z,rfl⟩⟩
  exact fun _ _ _ h k => (rel_pair.mp h).2.2.trans (rel_pair.mp k).2.2.symm

end MixedBV.Ground.Relative.Native.Signed.Fusion.Badges
end
