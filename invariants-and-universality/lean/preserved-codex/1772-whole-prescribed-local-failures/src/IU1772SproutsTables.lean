import IU1772EventsProduct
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


def Entry (A x b g : ZFSet.{u}) := pair x (pair b g) ∈ A
def LocalEdge (r P f i j : ZFSet.{u}) :=
  ∃ x ∈ r, ∃ y ∈ r, pair x i ∈ f ∧ pair y j ∈ f ∧ x ≠ y ∧ pair y x ∈ P
def Label (N r t A f i b : ZFSet.{u}) :=
  t ∈ b ∧ ∃ x ∈ r, pair x i ∈ f ∧ ∃ g ∈ N, Entry A x b g
def links (r t P f : ZFSet.{u}) := pairSep (LocalEdge r P f) t t
def labels (N r t A f : ZFSet.{u}) := pairSep (Label N r t A f) t r

variable {α : Type (u+1)} {ctx : Env N α} {r' t' O' A' P' E' U' D' : α → ZFSet.{u}}
variable {i' j' x' y' f' s' m' b' g' : α → ZFSet.{u}}

def entryTest (W : Space N) (A : Slot ctx A') (x : Slot ctx x') (b : Slot ctx b')
    (g : Slot ctx g') : Test ctx (fun v => Entry (A' v) (x' v) (b' v) (g' v)) := by
  apply (Test.ex (Test.and (Test.pairIs W b.up g.up Slot.new) (Test.edge W x.up Slot.new A.up))).iff_of
  intro v h
  exact ⟨fun ⟨_,_,e,k⟩ => by rw [Entry,← e]; exact k,fun k =>
    ⟨_,W.pairing (b.2 v h).2 (g.2 v h).2,rfl,k⟩⟩

def localTest (W : Space N) (r : Slot ctx r') (P : Slot ctx P') (f : Slot ctx f')
    (i : Slot ctx i') (j : Slot ctx j') :
    Test ctx (fun v => LocalEdge (r' v) (P' v) (f' v) (i' v) (j' v)) :=
  (Test.someIn W r (Test.someIn W r.up (Test.and (Test.edge W Slot.new.up i.up.up f.up.up) (Test.and (Test.edge W Slot.new j.up.up f.up.up) (Test.and (Test.not (Test.eq Slot.new.up Slot.new)) (Test.edge W Slot.new Slot.new.up P.up.up))))))

def labelTest (W : Space N) (r : Slot ctx r') (t : Slot ctx t') (A : Slot ctx A')
    (f : Slot ctx f') (i : Slot ctx i') (b : Slot ctx b') :
    Test ctx (fun v => Label N (r' v) (t' v) (A' v) (f' v) (i' v) (b' v)) :=
  (Test.and (Test.mem t b) (Test.someIn W r (Test.and (Test.edge W Slot.new i.up f.up) (Test.ex (entryTest W A.up.up Slot.new.up b.up.up Slot.new)))))

theorem links_in (d : Stock N r O t k Y Z) (pm : P ∈ N) (fm : f ∈ N) :
    links r t P f ∈ Y := by
  have W := d.space
  have v := (two pm fm).cons d.rm
  exact (d.py.2 _).mpr ⟨relation W (tmem d) (tmem d) v _
    (localTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up Slot.new.up Slot.new),rel_sub⟩

theorem labels_in (d : Stock N r O t k Y Z) (a : NumbersAt N r D A) (fm : f ∈ N) :
    labels N r t A f ∈ Z := by
  have W := d.space
  have v := ((two a.am fm).cons (tmem d)).cons d.rm
  refine (d.pz.2 _).mpr ⟨relation W (tmem d) d.rm v _
    (labelTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up (parameter v 3).up.up Slot.new.up Slot.new),?_⟩
  intro z h
  obtain ⟨i,it,b,br,rfl,tb,x,_,_,g,_,e⟩ := mem_pairSep.mp h
  exact pair_mem_prod.mpr ⟨it,(high_label d.toCut a br e tb).1⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
end
