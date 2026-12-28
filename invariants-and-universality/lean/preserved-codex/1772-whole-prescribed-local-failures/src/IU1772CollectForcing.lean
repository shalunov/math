import IU1772CollectAtoms
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {α : Type (u+1)} {ctx : Env M α}
variable {c d p : α → ZFSet.{u}}
variable (W : Space M)
include W

def forcesTest (φ : Sentence) (hc : Slot ctx c) (ho : Slot ctx d) (hp : Slot ctx p)
    {v : α → Nat → ZFSet.{u}} (hv : ∀ i, Slot ctx (fun w => v w i)) :
    Test ctx (fun w => Forces M (c w) (d w) (p w) (v w) φ) := by
  induction φ generalizing α with
  | eq i j => exact atomicEq W hc ho hp (hv i) (hv j)
  | mem i j => exact atomicMem W hc ho hp (hv i) (hv j)
  | conj _ _ a b => exact (a hc ho hp hv).and (b hc ho hp hv)
  | neg _ a =>
    exact (((Test.mem Slot.new hc.up).and ((Test.edge W Slot.new hp.up ho.up).and
      (a (v := fun w => v w.2) hc.up ho.up Slot.new (fun i => (hv i).up)))).ex).not
  | ex _ a =>
    exact ((certificate W hc.up Slot.new).and
      (a (v := fun w => push w.1 (v w.2)) hc.up ho.up hp.up (by
        intro i
        cases i with
        | zero => exact Slot.new
        | succ i => exact (hv i).up))).ex

def Request (M C O : ZFSet.{u}) (v : Nat → ZFSet.{u}) (φ : Sentence)
    (k σ : ZFSet.{u}) :=
  split M k fun τ p => Cert M C σ ∧ Forces M C O p (push σ (push τ v)) φ

def requestTest {x y : α → ZFSet.{u}} (φ : Sentence) (hc : Slot ctx c) (ho : Slot ctx d)
    {v : α → Nat → ZFSet.{u}} (hv : ∀ i, Slot ctx (fun w => v w i))
    (hk : Slot ctx x) (hs : Slot ctx y) :
    Test ctx (fun w => Request M (c w) (d w) (v w) φ (x w) (y w)) :=
  splitTest W hk (fun w τ p => Cert M (c w) (y w) ∧
    Forces M (c w) (d w) p (push (y w) (push τ (v w))) φ)
    ((certificate W hc.up.up hs.up.up).and
      (forcesTest W φ hc.up.up ho.up.up Slot.new
        (v := fun w => push (y w.2.2) (push w.2.1 (v w.2.2))) (by
          intro i
          match i with
          | 0 => exact hs.up.up
          | 1 => exact Slot.new.up
          | i+2 => exact (hv i).up.up)))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
end
