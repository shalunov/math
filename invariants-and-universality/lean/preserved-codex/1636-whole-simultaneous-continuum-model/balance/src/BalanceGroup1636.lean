import BalanceCubic1636
import IU156Levi
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

open IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement

def group (G : GroupCode V) (h : ∀ x y : Point G, ⁅⁅x,y⁆,y⁆ = 1) : Cubic G where
  br x y := ⁅x,y⁆
  df := by
    intro X D f g a b
    simp only [commutatorElement_def]
    exact ((a.mul b).mul a.inv).mul b.inv
  comm := fun _ _ p => (commutatorElement_eq_one_iff_commute.mp p).eq
  swap := commutatorElement_inv
  zero := commutatorElement_one_left
  neg := fun x y => (Levi.inv_left h x y).trans (commutatorElement_inv _ _).symm
  step := by
    intro x y z p
    calc
      ⁅x*y,z⁆ = (x * ⁅y,z⁆) * x⁻¹ * ⁅x,z⁆ := by simp only [commutatorElement_def];group
      _ = ⁅y,z⁆ * ⁅x,z⁆ := by rw [p,mul_inv_cancel_right]
  repeated := h
  rotate := Levi.cycle h
  cube := by
    intro x y z
    simpa only [pow_succ,pow_zero,one_mul] using Levi.cube h x y z
  four := Levi.four h

end Balance
end Interval
end IU1636.Relative
