import IU1772ReachProduct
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
variable {a b c d p q r x y z l : α → ZFSet.{u}}
variable (W : Space M)
include W

def certificate (hc : Slot ctx c) (hx : Slot ctx x) :
    Test ctx (fun v => Cert M (c v) (x v)) :=
  ((Test.mem hx.up Slot.new).and
    (Test.every W Slot.new (Test.every W Slot.new
      (Test.someIn W Slot.new.up.up (Test.someIn W hc.up.up.up.up
        (Test.pairIs W Slot.new.up Slot.new Slot.new.up.up)))))).ex

def triple (hp : Slot ctx p) (hx : Slot ctx x) (hy : Slot ctx y) (hr : Slot ctx r) :
    Test ctx (fun v => pair (p v) (pair (x v) (y v)) ∈ r v) := by
  apply ((Test.pairIs W hx.up hy.up Slot.new).and (Test.edge W hp.up Slot.new hr.up)).ex.iff_of
  intro v hv
  exact ⟨fun ⟨u,_,e,h⟩ => e ▸ h,fun h => ⟨_,W.pairing (hx.inside hv) (hy.inside hv),rfl,h⟩⟩

def sideTail (hc : Slot ctx c) (ho : Slot ctx d) (hr : Slot ctx r)
    (hw : Slot ctx p) (hx : Slot ctx x) (hb : Slot ctx b) :
    Test ctx (fun v => ∃ s ∈ c v, ∃ y ∈ M, ∃ t ∈ c v, pair s (p v) ∈ d v ∧
      pair y t ∈ b v ∧ pair s t ∈ d v ∧ pair s (pair (x v) y) ∈ r v) :=
  Test.someIn W hc ((Test.someIn W hc.up.up
    ((Test.edge W Slot.new.up.up hw.up.up.up ho.up.up.up).and
      ((Test.edge W Slot.new.up Slot.new hb.up.up.up).and
        ((Test.edge W Slot.new.up.up Slot.new ho.up.up.up).and
          (triple W Slot.new.up.up hx.up.up.up Slot.new.up hr.up.up.up))))).ex)

def side (hc : Slot ctx c) (ho : Slot ctx d) (hr : Slot ctx r)
    (hp : Slot ctx p) (ha : Slot ctx a) (hb : Slot ctx b) :
    Test ctx (fun v => EqFormula.Side M (c v) (d v) (r v) (p v) (a v) (b v)) :=
  (Test.every W hc.up ((Test.edge W Slot.new.up Slot.new ha.up.up).imp
    (Test.every W hc.up.up
      ((Test.edge W Slot.new hp.up.up.up ho.up.up.up).imp
        ((Test.edge W Slot.new Slot.new.up ho.up.up.up).imp
          (Test.every W hc.up.up.up ((Test.edge W Slot.new Slot.new.up ho.up.up.up.up).imp
            (sideTail W hc.up.up.up.up ho.up.up.up.up hr.up.up.up.up Slot.new
              Slot.new.up.up.up hb.up.up.up.up)))))))).all

def atomicEq (hc : Slot ctx c) (ho : Slot ctx d)
    (hp : Slot ctx p) (ha : Slot ctx a) (hb : Slot ctx b) :
    Test ctx (fun v => EqFormula.Forced M (c v) (d v) (p v) (a v) (b v)) :=
  ((Test.every W hc.up
    (((triple W Slot.new.up.up Slot.new.up Slot.new Slot.new.up.up.up).imp
      ((side W hc.up.up.up.up ho.up.up.up.up Slot.new.up.up.up Slot.new.up.up
        Slot.new.up Slot.new).and
       (side W hc.up.up.up.up ho.up.up.up.up Slot.new.up.up.up Slot.new.up.up
         Slot.new Slot.new.up))).all.all)).and (triple W hp.up ha.up hb.up Slot.new)).ex

def atomicMem (hc : Slot ctx c) (ho : Slot ctx d)
    (hp : Slot ctx p) (ha : Slot ctx a) (hb : Slot ctx b) :
    Test ctx (fun v => DecisionFormula.Member M (c v) (d v) (p v) (a v) (b v)) :=
  Test.every W hc ((Test.edge W Slot.new hp.up ho.up).imp
    (Test.someIn W hc.up ((Test.edge W Slot.new Slot.new.up ho.up.up).and
      (Test.someIn W hc.up.up.up ((Test.edge W Slot.new.up Slot.new hb.up.up.up.up).and
        ((Test.edge W Slot.new.up.up Slot.new ho.up.up.up.up).and
          (atomicEq W hc.up.up.up.up ho.up.up.up.up Slot.new.up.up ha.up.up.up.up
            Slot.new.up)))).ex)))

end MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
end
