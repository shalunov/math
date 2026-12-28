import BalanceCubic1636
import IU156LieEngel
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
open Derivation (Ring)

def lie (S' : Ring V) (h : ∀ x y, S'.br (S'.br x y) y = 1) : Cubic S'.G := by
  letI : CommGroup (Point S'.G) :=
    { (inferInstance : Group (Point S'.G)) with
      mul_comm := fun x y => Point.ext (S'.comm _ _ x.mem y.mem) }
  letI : LieRing (Additive (Point S'.G)) :=
    { (inferInstance : AddCommGroup (Additive (Point S'.G))) with
      bracket := fun x y => Additive.ofMul (S'.br x.toMul y.toMul)
      add_lie := fun _ _ _ => S'.addL _ _ _
      lie_add := fun _ _ _ => S'.addR _ _ _
      lie_self := fun _ => S'.self _
      leibniz_lie := fun _ _ _ => S'.jacobi _ _ _ }
  have e : LieEngel.Engel (Additive (Point S'.G)) := fun x y => h x.toMul y.toMul
  refine ⟨S'.br,?_,fun _ _ _ => mul_comm _ _,?_,S'.zeroL,?_,?_,h,?_,?_,?_⟩
  · intro X C f g a b
    exact DF.image (DF.ordered a.val b.val) (table_map.mp S'.table)
      (fun x => pair_mem (f x).mem (g x).mem)
  · intro x y
    exact inv_eq_of_mul_eq_one_right (S'.anti x y)
  · intro x y
    have u := S'.addL x x⁻¹ y
    rw [mul_inv_cancel,S'.zeroL] at u
    exact (inv_eq_of_mul_eq_one_right u.symm).symm
  · intro x y z _
    rw [S'.addL,mul_comm]
  · intro x y z
    exact (LieEngel.cycle e (Additive.ofMul z) (Additive.ofMul x) (Additive.ofMul y)).symm
  · intro x y z
    exact LieEngel.three_times e (Additive.ofMul x) (Additive.ofMul y) (Additive.ofMul z)
  intro x y z t
  exact LieEngel.class_three e (Additive.ofMul x) (Additive.ofMul y) (Additive.ofMul z) (Additive.ofMul t)

end Balance
end Interval
end IU1636.Relative
