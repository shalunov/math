import IU1772SummitsPeak
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Summits
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming Fusion.Crowns
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

def HeightAt (N r O D X Y J R Z x b v i : ZFSet.{u}) :=
  (v ∉ b ∧ EmptySet i) ∨ (v ∈ b ∧ ∃ B ∈ N, B = rim N r O D X R b b x ∧ LeastAt N X Y J R Z b B i)

def Seat (N r O D X Y J R Z x u : ZFSet.{u}) :=
  ∃ b ∈ r, ∃ y ∈ X, ∃ s ∈ Y, ∃ i ∈ b, u = copy b y s i ∧ pair x y ∈ R ∧ pair x s ∈ Z ∧
    ∃ v ∈ r, Info N y b v ∧ HeightAt N r O D X Y J R Z x b v i

theorem seat_read (g : Seat N r O D X Y J R Z x (copy b y s i)) :
    pair x y ∈ R ∧ pair x s ∈ Z ∧
    ∃ v ∈ r, Info N y b v ∧ HeightAt N r O D X Y J R Z x b v i := by
  obtain ⟨_,_,_,_,_,_,_,_,e,h⟩ := g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := copy_eq.mp e
  exact h

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d
variable (dr : Drawing N r D X H R)
include dr
variable (ha : Lists N r O k Δ T D X R Y Z)
include ha

theorem seat_mem : pairSep (Seat N r O D X Y J R Z) r P ∈ N := by
  have W := d.space
  have v := ((((((two dr.rm ha.zm).cons d.led.jm).cons d.py.1).cons d.cv.xm).cons dr.dm).cons d.om).cons d.rm
  exact relation W d.rm (pm d) v _
    (Test.someIn W (parameter v 0).up.up (Test.someIn W (parameter v 3).up.up.up (Test.someIn W (parameter v 4).up.up.up.up (Test.someIn W Slot.new.up.up (Test.and (Keys.copyTest W Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new Slot.new.up.up.up.up) (Test.and (Test.edge W Slot.new.up.up.up.up.up Slot.new.up.up (parameter v 6).up.up.up.up.up.up) (Test.and (Test.edge W Slot.new.up.up.up.up.up Slot.new.up (parameter v 7).up.up.up.up.up.up) (Test.someIn W (parameter v 0).up.up.up.up.up.up (Test.and (infoTest W Slot.new.up.up.up Slot.new.up.up.up.up Slot.new) (Test.or (Test.and (Test.not (Test.mem Slot.new Slot.new.up.up.up.up)) (Test.EmptySet W Slot.new.up)) (Test.and (Test.mem Slot.new Slot.new.up.up.up.up) (Test.ex (Test.and (rimTest W (parameter v 0).up.up.up.up.up.up.up.up (parameter v 1).up.up.up.up.up.up.up.up (parameter v 2).up.up.up.up.up.up.up.up (parameter v 3).up.up.up.up.up.up.up.up (parameter v 6).up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up Slot.new.up.up.up.up.up Slot.new.up.up.up.up.up.up.up Slot.new) (leastTest W (parameter v 3).up.up.up.up.up.up.up.up (parameter v 4).up.up.up.up.up.up.up.up (parameter v 5).up.up.up.up.up.up.up.up (parameter v 6).up.up.up.up.up.up.up.up (parameter v 7).up.up.up.up.up.up.up.up Slot.new.up.up.up.up.up Slot.new Slot.new.up.up))))))))))))))

theorem seat_exists (h : x ∈ r) : ∃ u ∈ P, Seat N r O D X Y J R Z x u := by
  have W := d.space
  obtain ⟨y,f,_⟩ := dr.map.1.1.2 _ h
  obtain ⟨s,g,_⟩ := ha.fn.2 _ h
  have hx := (pair_mem_prod.mp (dr.map.1.1.1 f)).2
  have sy := (pair_mem_prod.mp (ha.fn.1 g)).2
  obtain ⟨b,bb,v,vr,p⟩ := d.cv.total _ hx
  obtain ⟨c,_,cut⟩ := cuts d.toAtlas bb
  have stock := list_stock d dr ha f p cut g
  have db := (sides d.toAtlas cut).1
  have k : ∃ i ∈ b, HeightAt N r O D X Y J R Z x b v i := by
    by_cases vb : v ∈ b
    · obtain ⟨i,e⟩ := peak_exists d dr ha cut (show Crowns.Active N X R b b x from
        ⟨_,hx,f,_,vb,p⟩)
      have bm := cmem db
      exact ⟨i,e.1,.inr ⟨vb,_,rim_mem d dr bm bm (W.down d.rm h),rfl,e⟩⟩
    exact ⟨_,db.rc.1.1.1 _ db.tc _ (t0 d.toCut),.inl ⟨vb,fun ⟨_,u,_⟩ => notMem_empty _ u⟩⟩
  obtain ⟨i,ib,l⟩ := k
  have u := copy_make d.toAtlas d.py cut hx vr p stock ib
  rw [← d.vertices] at u
  exact ⟨_,u,b,db.cr,y,hx,s,sy,i,ib,rfl,f,g,v,vr,p,l⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Summits
end
