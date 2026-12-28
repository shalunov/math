import IU1772DiagonalsSquare
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Diagonals
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Light (N r H C x : ZFSet.{u}) :=
  ∃ B ∈ N, Neighbors r H x B ∧ Below N B C
def Has (N r H y b : ZFSet.{u}) :=
  Infinite N b ∧ ∃ B ∈ N, Neighbors r H y B ∧ EqualSize N B b
def Glimpse (N r H C x b : ZFSet.{u}) :=
  Light N r H C x ∧ ∃ y ∈ r, pair x y ∈ H ∧ Has N r H y b

variable {α : Type (u+1)} {ctx : Env N α} {r' H' C' x' y' b' : α → ZFSet.{u}}

def lightTest (W : Space N) (r : Slot ctx r') (H : Slot ctx H') (C : Slot ctx C') (x : Slot ctx x') :
    Test ctx (fun i => Light N (r' i) (H' i) (C' i) (x' i)) :=
  (Test.ex (Test.and (Test.Neighbors W r.up H.up x.up Slot.new) (Test.Below W Slot.new C.up)))

def hasTest (W : Space N) (r : Slot ctx r') (H : Slot ctx H') (y : Slot ctx y') (b : Slot ctx b') :
    Test ctx (fun i => Has N (r' i) (H' i) (y' i) (b' i)) :=
  (Test.and (Test.Infinite W b) (Test.ex (Test.and (Test.Neighbors W r.up H.up y.up Slot.new) (Test.EqualSize W Slot.new b.up))))

def glimpseTest (W : Space N) (r : Slot ctx r') (H : Slot ctx H') (C : Slot ctx C')
    (x : Slot ctx x') (b : Slot ctx b') :
    Test ctx (fun i => Glimpse N (r' i) (H' i) (C' i) (x' i) (b' i)) :=
  (Test.and (lightTest W r H C x) (Test.someIn W r (Test.and (Test.edge W x.up Slot.new H.up) (hasTest W r.up H.up Slot.new b.up))))

theorem label_unique (d : LimitBase N r O) (ar : a ∈ r) (br : b ∈ r)
    (h : Has N r H y a) (k : Has N r H y b) : a = b := by
  obtain ⟨ia,B,m,p,e⟩ := h
  obtain ⟨ib,C,_,q,l⟩ := k
  exact same_label d ar br ia ib m e ((neighborhood_eq q).trans (neighborhood_eq p).symm ▸ l)

def bank (N r H C a : ZFSet.{u}) :=
  pairSep (fun x b => (x = a ∧ b ∈ a) ∨ (x ∈ a ∧ Glimpse N r H C x b)) (insert a a) r

theorem bank_mem (W : Space N) (rm : r ∈ N) (hm : H ∈ N) (cm : C ∈ N) (am : a ∈ N) :
    bank N r H C a ∈ N := by
  have v := ((two cm am).cons hm).cons rm
  exact relation W (insert_mem W am am) rm v _
    (Test.or (Test.and (Test.eq Slot.new.up (parameter v 3).up.up) (Test.mem Slot.new (parameter v 3).up.up)) (Test.and (Test.mem Slot.new.up (parameter v 3).up.up) (glimpseTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up Slot.new.up Slot.new)))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Diagonals
end
