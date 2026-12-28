import IU1772UniformityLanguage
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
section
variable {α : Type (u+1)} {ctx : Env N α} {a b c d e f g i j k l o p q r s x y : α → ZFSet.{u}}
variable (W : Space N)
include W

def inEnvsTest (ho : Slot ctx o) (hu : Slot ctx a) (ha : Slot ctx b) :
    Test ctx (fun v => InEnvs N (o v) (a v) (b v)) :=
  ((Test.mem Slot.new ha.up).iff (Test.func W ho.up hu.up Slot.new)).all

def acceptTest (r : labels ctx) (ho : Slot ctx o) (hu : Slot ctx a) (ha : Slot ctx b)
    (hc : Slot ctx c) (hv : Slot ctx d) :
    Test ctx (fun v => Accept N (o v) (a v) (b v) (c v) (d v)) :=
  splitTest W hc (fun v i F => ∃ j ∈ o v, Step i j ∧ ∃ S ∈ N, Correct (o v) (a v) (b v) F j S ∧
    pair i (d v) ∈ S)
    (Test.someIn W ho.up.up
      ((Test.Step W Slot.new.up.up Slot.new).and
        ((correctTest W r.up.up.up.up ho.up.up.up.up hu.up.up.up.up ha.up.up.up.up
          Slot.new.up.up Slot.new.up Slot.new).and
            (Test.edge W Slot.new.up.up.up hv.up.up.up.up Slot.new)).ex))

def internalTest (r : labels ctx) (ho : Slot ctx o) (hc : Slot ctx c) (hu : Slot ctx a)
    (hy : Slot ctx b) : Test ctx (fun v => Internal N (o v) (c v) (a v) (b v)) :=
  (subTest W hy hu).and
    ((inEnvsTest W ho.up hu.up Slot.new).imp
      ((inEnvsTest W ho.up.up hy.up.up Slot.new).imp
        (Test.every W hc.up.up (Test.every W Slot.new.up
          ((acceptTest W r.up.up.up.up ho.up.up.up.up hy.up.up.up.up Slot.new.up.up
            Slot.new.up Slot.new).iff
            (acceptTest W r.up.up.up.up ho.up.up.up.up hu.up.up.up.up Slot.new.up.up.up
              Slot.new.up Slot.new))))).all).all
end

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
