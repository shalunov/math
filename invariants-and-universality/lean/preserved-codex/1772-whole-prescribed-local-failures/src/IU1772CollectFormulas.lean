import IU1772CollectExtension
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


variable {α : Type (u+1)} {ctx : Env N α} {a b : α → ZFSet.{u}}
def smallTest (W : Space N) (hc : Slot ctx a) (hx : Slot ctx b) :
    Test ctx (fun w => SmallObject N (a w) (b w)) :=
  ((transTest W Slot.new).and ((Test.mem hx.up Slot.new).and (belowTest W hc.up Slot.new))).ex

def pointCode (W : Space N) := (Ceiling.pointTest W (arg N 2) (arg N 1) (arg N 0)).code
def smallCode (W : Space N) := (smallTest W (arg N 1) (arg N 0)).code

theorem point_code (W : Space M) (W' : Space N) : pointCode W = pointCode W' := rfl
theorem small_code (W : Space M) (W' : Space N) : smallCode W = smallCode W' := rfl

theorem point_spec (W : Space M) (W' : Space N) {v} (hv : Params N v) :
    Holds N v (pointCode W) ↔ Ceiling.Point N (v 2) (v 1) (v 0) := by
  rw [point_code W W']
  exact (Ceiling.pointTest W' (arg N 2) (arg N 1) (arg N 0)).sound v hv

theorem small_spec (W : Space M) (W' : Space N) {v} (hv : Params N v) :
    Holds N v (smallCode W) ↔ SmallObject N (v 1) (v 0) := by
  rw [small_code W W']
  exact (smallTest W' (arg N 1) (arg N 0)).sound v hv

end MixedBV.Ground.Relative.Native.Signed.Fusion.Collect
end
