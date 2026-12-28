import IU1772SiteFamilyAll
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def rangeSet (D U K : ZFSet.{u}) := prod {D} U ∪ prod D K

def FromSite (M F i : ZFSet.{u}) (p : ZFSet.{u} → ZFSet.{u} → Prop) :=
  ∃ C ∈ M, ∃ O ∈ M, pair i (pair C O) ∈ F ∧ p C O

def Permit (M D U A S F i x : ZFSet.{u}) :=
  (i ∈ S ∧ ∃ p ∈ U, x = pair D p ∧ pair i p ∈ A) ∨
    (i ∉ S ∧ FromSite M F i (fun C _ => ∃ p ∈ C, x = pair i p))

def Strong (M R S F i x y : ZFSet.{u}) :=
  ComparePairs M x y (fun _ p _ q => (i ∈ S ∧ AtLe R i p q) ∨
    (i ∉ S ∧ FromSite M F i (fun _ O => pair p q ∈ O)))

def domain (M D U A S F K : ZFSet.{u}) :=
  pairSep (Permit M D U A S F) D (rangeSet D U K)

def order (M D U R S F K : ZFSet.{u}) :=
  let X := rangeSet D U K
  pairSep (fun i x => split M x (Strong M R S F i)) D (prod X X)

section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t u v w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W

def permitTest (hd : Slot ctx d) (hu : Slot ctx u) (ha : Slot ctx a)
    (hs : Slot ctx s) (hf : Slot ctx f) (hi : Slot ctx i) (hx : Slot ctx x) :
    Test ctx (fun w => Permit M (d w) (u w) (a w) (s w) (f w) (i w) (x w)) :=
  ((Test.mem hi hs).and (Test.someIn W hu ((Test.pairIs W hd.up Slot.new hx.up).and
    (Test.edge W hi.up Slot.new ha.up)))).or
    ((Test.mem hi hs).not.and ((atTest W hf.up.up hi.up.up Slot.new.up Slot.new).and
      (Test.someIn W Slot.new.up (Test.pairIs W hi.up.up.up Slot.new hx.up.up.up))).ex.ex)

def strongTest (hr : Slot ctx r) (hs : Slot ctx s) (hf : Slot ctx f)
    (hi : Slot ctx i) (hx : Slot ctx x) (hy : Slot ctx y) :
    Test ctx (fun w => Strong M (r w) (s w) (f w) (i w) (x w) (y w)) := by
  have b := Test.mem hi.up.up.up.up hs.up.up.up.up
  exact cmpTest W hx hy (fun w _ p _ q => (i w ∈ s w ∧ AtLe (r w) (i w) p q) ∨
    (i w ∉ s w ∧ FromSite M (f w) (i w) (fun _ O => pair p q ∈ O)))
    ((b.and (atTest W hr.up.up.up.up hi.up.up.up.up Slot.new.up.up Slot.new)).or
      (b.not.and ((atTest W hf.up.up.up.up.up.up hi.up.up.up.up.up.up Slot.new.up Slot.new).and
        (Test.edge W Slot.new.up.up.up.up Slot.new.up.up Slot.new)).ex.ex))
end
end MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
end
