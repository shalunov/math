import IU1772CrownsHalo
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crowns
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

def AtList (N r O k Δ T D X R x s : ZFSet.{u}) :=
  ∃ y ∈ X, pair x y ∈ R ∧ ∃ b ∈ r, ∃ v ∈ r, Info N y b v ∧
    ∃ c ∈ r, CutAt N r k Δ T b c ∧
      ((v ∈ c ∧ ∃ h ∈ N, h = rim N r O D X R b c x ∧ s = collect X h R) ∨
       (v ∉ c ∧ EmptySet s))

structure Lists (N r O k Δ T D X R Y Z : ZFSet.{u}) : Prop where
  zm : Z ∈ N
  fn : IsFunc r Y Z
  read : ∀ x s, pair x s ∈ Z → AtList N r O k Δ T D X R x s

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d
variable (dr : Drawing N r D X H R)
include dr

theorem list_mem : pairSep (AtList N r O k Δ T D X R) r Y ∈ N := by
  have W := d.space
  have v := ((((((two d.cv.xm dr.rm).cons dr.dm).cons d.tau).cons d.index).cons
    (km d.toCut)).cons d.om).cons d.rm
  exact relation W d.rm d.py.1 v _
    (Test.someIn W (parameter v 6).up.up (Test.and (Test.edge W Slot.new.up.up Slot.new (parameter v 7).up.up.up) (Test.someIn W (parameter v 0).up.up.up (Test.someIn W (parameter v 0).up.up.up.up (Test.and (infoTest W Slot.new.up.up Slot.new.up Slot.new) (Test.someIn W (parameter v 0).up.up.up.up.up (Test.and (cutTest W (parameter v 0).up.up.up.up.up.up (parameter v 2).up.up.up.up.up.up (parameter v 3).up.up.up.up.up.up (parameter v 4).up.up.up.up.up.up Slot.new.up.up Slot.new) (Test.or (Test.and (Test.mem Slot.new.up Slot.new) (Test.ex (Test.and (rimTest W (parameter v 0).up.up.up.up.up.up.up (parameter v 1).up.up.up.up.up.up.up (parameter v 5).up.up.up.up.up.up.up (parameter v 6).up.up.up.up.up.up.up (parameter v 7).up.up.up.up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new.up.up.up.up.up.up Slot.new) (unionAtTest W (parameter v 6).up.up.up.up.up.up.up Slot.new (parameter v 7).up.up.up.up.up.up.up Slot.new.up.up.up.up.up)))) (Test.and (Test.not (Test.mem Slot.new.up Slot.new)) (Test.EmptySet W Slot.new.up.up.up.up))))))))))

theorem lists : ∃ Z, Lists N r O k Δ T D X R Y Z := by
  have W := d.space
  have all (x) (h : x ∈ r) : ∃ s ∈ Y, AtList N r O k Δ T D X R x s := by
    obtain ⟨y,g,_⟩ := dr.map.1.1.2 _ h
    have yx := (pair_mem_prod.mp (dr.map.1.1.1 g)).2
    obtain ⟨b,bb,v,vr,e⟩ := d.cv.total _ yx
    obtain ⟨c,cr,u⟩ := cuts d.toAtlas bb
    have br := (mem_sep.mp bb).1
    by_cases z : v ∈ c
    · have q := halo_stock d dr u (show Active N X R b c x from ⟨_,yx,g,_,z,e⟩)
      have m := rim_mem d dr (W.down d.rm br) (W.down d.rm cr) (W.down d.rm h)
      have sy := (d.py.2 _).mpr ⟨(short_iff.mp q).2.1,fun _ k => (collect_iff.mp k).1⟩
      exact ⟨_,sy,_,yx,g,_,br,_,vr,e,_,cr,u,.inl ⟨z,_,m,rfl,rfl⟩⟩
    have em := empty_mem W d.rm
    have ze : EmptySet (∅ : ZFSet.{u}) := fun ⟨_,k,_⟩ => notMem_empty _ k
    exact ⟨_,(d.py.2 _).mpr ⟨em,fun _ h => (notMem_empty _ h).elim⟩,_,yx,g,
      _,br,_,vr,e,_,cr,u,.inr ⟨z,ze⟩⟩
  obtain ⟨Z,m,f,l⟩ := internal_choice W d.ac d.rm d.py.1 (list_mem d dr) all
  exact ⟨_,m,f,l⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Crowns
end
