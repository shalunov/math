import IU1772AdmissibleTerms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
section
variable {α : Type (u+1)} {ctx : Env M α}
variable {a b c d e f g h i j k l o p q r s t w x y z : α → ZFSet.{u}}
variable (W : Space M)
include W

def envelopeTest (hh : Slot ctx h) (ha : Slot ctx a) (hu : Slot ctx x) :
    Test ctx (fun v => Envelope (h v) (a v) (x v)) :=
  (transTest W hu).and ((subTest W hh hu).and (subTest W ha hu))

def enclosesTest (hh : Slot ctx h) (ha : Slot ctx a) (hc : Slot ctx c) :
    Test ctx (fun v => Encloses M (h v) (a v) (c v)) :=
  ((envelopeTest W hh.up ha.up Slot.new).and
    ((Test.Infinite W Slot.new).and (Test.Below W Slot.new.up Slot.new)).ex).ex.imp
    ((envelopeTest W hh.up ha.up Slot.new).and (belowTest W hc.up Slot.new)).ex

def ampleTest (hl : Slot ctx l) (hp : Slot ctx p) (hh : Slot ctx h)
    (ha : Slot ctx a) (hc : Slot ctx c) :
    Test ctx (fun v => Ample M (l v) (p v) (h v) (a v) (c v)) :=
  (Test.mem hl hc).and ((Test.Infinite W hc).and ((Test.regular W hc).and
    ((belowTest W hc hp).and (((Test.mem hl.up Slot.new).and ((Test.Infinite W Slot.new).and
      ((onProd W Slot.new Slot.new (fun v x => Below M x v.1)
        (Test.Below W Slot.new Slot.new.up)).and (Test.next W Slot.new hc.up)))).ex.and
        (enclosesTest W hh ha hc)))))

def numbersTest (ha : Slot ctx a) (hc : Slot ctx c) (hj : Slot ctx j) (hs : Slot ctx s) :
    Test ctx (fun v => NumbersFor M (a v) (c v) (j v) (s v)) :=
  (Test.ordinal W hs).and (((onProd W hc.up hc.up
    (fun v z => Pow M (prod z (a v.2)) v.1)
    (onProd W Slot.new ha.up.up (fun v z => Pow M z v.2.1) (powIs W Slot.new Slot.new.up.up))).and
    (onProd W hc.up Slot.new (fun v z => Injects z (s v.2) (j v.2))
      (Test.inj W Slot.new hs.up.up hj.up.up))).ex.iff_of fun _ _ =>
      ⟨fun ⟨Y,_,h⟩ => ⟨Y,h⟩,fun ⟨Y,q,l⟩ => ⟨Y,q.1,q,l⟩⟩)

end
end MixedBV.Ground.Relative.Native.Signed.Fusion.Admissible
end
