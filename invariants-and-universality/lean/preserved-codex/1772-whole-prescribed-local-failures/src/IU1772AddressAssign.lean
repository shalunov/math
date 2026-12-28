import IU1772AddressPointer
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

def Ticket (N r k D A F G I x b v i j h s : ZFSet.{u}) :=
  pair x b ∈ F ∧ (∃ g ∈ N, Entry A x v g) ∧
    (∃ f ∈ N, Entry G b h f ∧ pair x i ∈ f) ∧ SlotOf N r G I b x j ∧
    ∃ a ∈ r, Band N r k a b ∧ s = record N r D F G a b x

def Assignment (N r k D A F G I x y : ZFSet.{u}) :=
  ∃ b ∈ N, ∃ v ∈ N, ∃ i ∈ N, ∃ j ∈ N, ∃ h ∈ N, ∃ s ∈ N, y = name b v i j h s ∧
    Ticket N r k D A F G I x b v i j h s

theorem assigned (a : Assignment N r k D A F G I x (name b v i j h s)) :
    Ticket N r k D A F G I x b v i j h s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,e,w⟩ := a
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := name_eq.mp e
  exact w

variable (d : Atlas N r O t k Δ T U I)
include d
variable (pc : Filtration.Placed N r O k D A F U G)
include pc

theorem assign_mem (xm : X ∈ N) :
    pairSep (Assignment N r k D A F G I) r X ∈ N := by
  have W := d.space
  have v := (((((two pc.gm d.charts.im).cons pc.fm).cons pc.nums.am).cons pc.dm).cons
    (km d.toCut)).cons d.rm
  exact relation W d.rm xm v _
    (Test.ex (Test.ex (Test.ex (Test.ex (Test.ex (Test.ex (Test.and (nameTest W Slot.new.up.up.up.up.up Slot.new.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new Slot.new.up.up.up.up.up.up) (Test.and (Test.edge W Slot.new.up.up.up.up.up.up.up Slot.new.up.up.up.up.up (parameter v 4).up.up.up.up.up.up.up.up) (Test.and (Test.ex (entryTest W (parameter v 3).up.up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up Slot.new)) (Test.and (Test.ex (Test.and (entryTest W (parameter v 5).up.up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up.up Slot.new.up.up Slot.new) (Test.edge W Slot.new.up.up.up.up.up.up.up.up Slot.new.up.up.up.up Slot.new))) (Test.and (slotOfTest W (parameter v 0).up.up.up.up.up.up.up.up (parameter v 5).up.up.up.up.up.up.up.up (parameter v 6).up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up Slot.new.up.up.up.up.up.up.up Slot.new.up.up) (Test.someIn W (parameter v 0).up.up.up.up.up.up.up.up (Test.and (bandTest W (parameter v 0).up.up.up.up.up.up.up.up.up (parameter v 1).up.up.up.up.up.up.up.up.up Slot.new Slot.new.up.up.up.up.up.up) (recordTest W (parameter v 0).up.up.up.up.up.up.up.up.up (parameter v 2).up.up.up.up.up.up.up.up.up (parameter v 4).up.up.up.up.up.up.up.up.up (parameter v 5).up.up.up.up.up.up.up.up.up Slot.new Slot.new.up.up.up.up.up.up Slot.new.up.up.up.up.up.up.up.up Slot.new.up))))))))))))))

theorem assign_exists (py : Pow N (prod r r) Y) (xr : x ∈ r) :
    ∃ y ∈ raws N r k Δ T (degrees N r O) Y, Assignment N r k D A F G I x y := by
  have W := d.space
  have tr : Transitive N := fun _ h _ l => W.down h l
  have o := d.sing.1.1.1
  obtain ⟨b,e,_⟩ := pc.fn.2 _ xr
  have bb := (pair_mem_prod.mp (pc.fn.1 e)).2
  obtain ⟨a,w⟩ := (bands_iff o).mp bb
  obtain ⟨c,l⟩ := choice_exists Δ T a b
  obtain ⟨h,f,g⟩ := pc.has _ bb
  obtain ⟨hb,⟨_,_,_,inj,_⟩,_⟩ := pc.reads _ _ _ g
  obtain ⟨i,z,_⟩ := inj.1.2 _ (pc.exactAt _ _ e).1
  have ib := (pair_mem_prod.mp (inj.1.1 z)).2
  obtain ⟨v,vr,m,p⟩ := pc.nums.entries _ xr
  obtain ⟨j,jb,q⟩ := slot_exists d pc w e
  have s := record_short d pc w l xr
  have bm := W.down d.rm w.1
  have y := (raw_iff d py w l).mpr (bin_iff.mpr
    ⟨⟨valid_degree d vr (pc.nums.value _ _ _ p).1,ib⟩,⟨jb,hb⟩,s⟩)
  exact ⟨name _ _ _ _ _ _,y,b,bm,v,W.down d.rm vr,i,W.down bm ib,j,W.down bm jb,h,W.down bm hb,_,
    (short_iff.mp s).2.1,rfl,e,⟨_,count_entry W pc.nums p,p⟩,
    ⟨_,(field_mem tr (field_mem tr (W.down pc.gm g)).2).2,g,z⟩,q,
    a,o.1 _ w.1 _ w.2.2.2.1,w,rfl⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Address
end
