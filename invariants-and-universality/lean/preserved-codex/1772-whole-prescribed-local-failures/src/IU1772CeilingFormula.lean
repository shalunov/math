import IU1772CeilingPointed
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


variable {α : Type (u+1)} {ctx : Env N α} {a b c d e l s t : α → ZFSet.{u}}
variable (W : Space N)
include W

def transTest (hu : Slot ctx a) : Test ctx (fun w => Transitive (a w)) :=
  Test.every W hu (Test.every W Slot.new (Test.mem Slot.new hu.up.up))

def linkTest (hu : Slot ctx a) (hf : Slot ctx b) (hj : Slot ctx c) (hk : Slot ctx d) :
    Test ctx (fun w => Link (a w) (b w) (c w) (d w)) :=
  Test.someIn W hu (Test.someIn W hu.up
    ((Test.edge W Slot.new.up hj.up.up hf.up.up).and
      ((Test.edge W Slot.new hk.up.up hf.up.up).and (Test.mem Slot.new.up Slot.new))))

def presentsTest (hc : Slot ctx a) (hu : Slot ctx b) (hf : Slot ctx c) (hr : Slot ctx d) :
    Test ctx (fun w => Presents (a w) (b w) (c w) (d w)) :=
  Test.every W hc (Test.every W hc.up ((Test.edge W Slot.new.up Slot.new hr.up.up).iff
    (linkTest W hu.up.up hf.up.up Slot.new.up Slot.new)))

def decodedTest (hc : Slot ctx a) (hi : Slot ctx b) (hr : Slot ctx c) (hx : Slot ctx d) :
    Test ctx (fun w => ∃ U ∈ N, ∃ k ∈ a w, ∃ f ∈ N,
      Transitive U ∧ d w ∈ U ∧ Injects U k f ∧ pair (d w) (b w) ∈ f ∧ Presents (a w) U f (c w)) :=
  (Test.someIn W hc.up
    (((transTest W Slot.new.up.up).and ((Test.mem hx.up.up.up Slot.new.up.up).and
      ((Test.inj W Slot.new.up.up Slot.new.up Slot.new).and
        ((Test.edge W hx.up.up.up hi.up.up.up Slot.new).and
          (presentsTest W hc.up.up.up Slot.new.up.up Slot.new hr.up.up.up))))).ex)).ex

def pointTest (hc : Slot ctx a) (hz : Slot ctx b) (hx : Slot ctx d) :
    Test ctx (fun w => Point N (a w) (b w) (d w)) :=
  splitTest W hz (fun w i r => ∃ U ∈ N, ∃ k ∈ a w, ∃ f ∈ N,
    Transitive U ∧ d w ∈ U ∧ Injects U k f ∧ pair (d w) i ∈ f ∧ Presents (a w) U f r)
    (decodedTest W hc.up.up Slot.new.up Slot.new hx.up.up)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
