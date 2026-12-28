import BalanceTransport1636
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

instance : Group (Quad G) where
  mul_assoc _ _ _ := Quad.eq (mul_assoc ..) (mul_assoc ..) (mul_assoc ..) (mul_assoc ..)
  one_mul _ := Quad.eq (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  mul_one _ := Quad.eq (mul_one _) (mul_one _) (mul_one _) (mul_one _)
  inv_mul_cancel _ := Quad.eq (inv_mul_cancel _) (inv_mul_cancel _) (inv_mul_cancel _) (inv_mul_cancel _)

variable {s : Letters G} {x y z w : Seq G}

namespace Eqn
theorem refl (s : Letters G) (x : Seq G) : Eqn s x x := by
  unfold Eqn
  rw [mul_inv_cancel]
  exact Null.unit s

theorem symm (p : Eqn s x y) : Eqn s y x := by
  have t := Null.inv p
  rw [mul_inv_rev,inv_inv] at t
  exact t

theorem trans (p : Eqn s x y) (q : Eqn s y z) : Eqn s x z := by
  have t := Null.mul p q
  rw [mul_assoc,inv_mul_cancel_left] at t
  exact t

theorem of_eq (s : Letters G) (p : ∀ i, V.mem i V.omegaTwo → x i = y i) : Eqn s x y := by
  apply (Null.unit s).congr
  intro i hi
  change 1 = x i * (y i)⁻¹
  rw [p _ hi,mul_inv_cancel]

theorem right (p : Eqn s x y) (z : Seq G) : Eqn s (x*z) (y*z) := by
  unfold Eqn
  rw [mul_inv_rev,mul_assoc,mul_inv_cancel_left]
  exact p

theorem scale {f : Point G → Point G} (p : Eqn s x y) (l : Scalar s f) :
    Eqn s (fun i => (x i).map f) (fun i => (y i).map f) := by
  apply (l.null p).congr
  intro i _
  have e (x y) : f (x*y⁻¹) = f x * (f y)⁻¹ := by rw [l.add,l.neg]
  exact Quad.eq (e (x i).x (y i).x) (e (x i).y (y i).y) (e (x i).u (y i).u) (e (x i).v (y i).v)

theorem one_iff : Eqn s x 1 ↔ Null s x := by rw [Eqn,inv_one,mul_one]

theorem flip (x y : Seq G) : (action s x y)⁻¹ = action s y x := by
  funext i
  exact Quad.eq (s.swap (x i).x (y i).x) (s.swap (x i).y (y i).y)
    (s.swap (x i).u (y i).u) (s.swap (x i).v (y i).v)
end Eqn

end Balance
end Interval
end IU1636.Relative
