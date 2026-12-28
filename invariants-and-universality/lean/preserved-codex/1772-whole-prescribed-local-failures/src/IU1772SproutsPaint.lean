import IU1772SproutsRead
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


def tint (N r t P A f i : ZFSet.{u}) :=
  state i (links r t P f) (labels N r t A f)

def Painted (N r O t P E U A x s : ZFSet.{u}) :=
  ∃ f ∈ N, pair (patch N O r E x) f ∈ U ∧ ∃ i ∈ t, pair x i ∈ f ∧ s = tint N r t P A f i

theorem paint_mem (d : Stock N r O t k Y Z) (p : Parents N r O D F P)
    (a : NumbersAt N r D A) (u : ChartsAt N r O t D P U) :
    pairSep (Painted N r O t P (pieces N r t D P) U A) r (states t Y Z) ∈ N := by
  have W := d.space
  have em := pieces_mem p (tmem d)
  have v := ((((((two u.um a.am).cons em).cons p.pm).cons (tmem d)).cons d.om).cons d.rm)
  refine relation W d.rm (states_fit d).1 v _ ?_
  apply (Test.ex (Test.and (Test.ex (Test.and (patchTest W (parameter v 1).up.up.up.up (parameter v 0).up.up.up.up (parameter v 4).up.up.up.up Slot.new.up.up.up Slot.new) (Test.edge W Slot.new Slot.new.up (parameter v 5).up.up.up.up))) (Test.someIn W (parameter v 2).up.up.up (Test.and (Test.edge W Slot.new.up.up.up Slot.new Slot.new.up) (Test.ex (Test.ex (Test.and (linksTest W (parameter v 0).up.up.up.up.up.up (parameter v 2).up.up.up.up.up.up (parameter v 3).up.up.up.up.up.up Slot.new.up.up.up Slot.new.up) (Test.and (labelsTest W (parameter v 0).up.up.up.up.up.up (parameter v 2).up.up.up.up.up.up (parameter v 6).up.up.up.up.up.up Slot.new.up.up.up Slot.new) (stateTest W Slot.new.up.up Slot.new.up Slot.new Slot.new.up.up.up.up))))))))).iff_of
  rintro ⟨s,x,w⟩ q
  change _ ↔ Painted N r O t P (pieces N r t D P) U A x s
  constructor
  · rintro ⟨f,hm,⟨c,_,e,g⟩,i,h,l,y,_,z,_,eq,k,j⟩
    refine ⟨f,hm,by rw [← show c = patch N O r (pieces N r t D P) x from e]; exact g,i,h,l,?_⟩
    rw [tint,← show y = links r t P f from eq,← show z = labels N r t A f from k]
    exact j
  rintro ⟨f,hm,c,i,h,l,rfl⟩
  have tr : Transitive N := fun _ g _ b => W.down g b
  exact ⟨f,hm,⟨_,(field_mem tr (W.down u.um c)).1,rfl,c⟩,i,h,l,_,
    W.down d.py.1 (links_in d p.pm hm),_,W.down d.pz.1 (labels_in d a hm),rfl,rfl,rfl⟩

structure Paint (N r O t D P U A H : ZFSet.{u}) : Prop where
  hm : H ∈ N
  all : ∀ x ∈ r, ∃ s, pair x s ∈ H
  read : ∀ x s, pair x s ∈ H → Painted N r O t P (pieces N r t D P) U A x s

theorem paint (d : Stock N r O t k Y Z) (p : Parents N r O D F P)
    (a : NumbersAt N r D A) (u : ChartsAt N r O t D P U) :
    ∃ H, Paint N r O t D P U A H ∧ IsFunc r (states t Y Z) H := by
  have W := d.space
  have all (x) (h : x ∈ r) : ∃ s ∈ states t Y Z, Painted N r O t P (pieces N r t D P) U A x s := by
    obtain ⟨f,c⟩ := u.charts _ h
    have tr : Transitive N := fun _ g _ b => W.down g b
    have fm := (field_mem tr (W.down u.um c)).2
    have g := u.maps _ _ c
    obtain ⟨i,l,_⟩ := g.1.2 x (patch_self W d.digits d.rm h)
    have it := (pair_mem_prod.mp (g.1.1 l)).2
    exact ⟨_,state_iff.mpr ⟨it,links_in d p.pm fm,labels_in d a fm⟩,_,fm,c,i,it,l,rfl⟩
  obtain ⟨H,m,f,l⟩ := internal_choice W d.ac d.rm (states_fit d).1 (paint_mem d p a u) all
  exact ⟨_,⟨m,fun _ h => (f.2 _ h).exists,l⟩,f⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
end
