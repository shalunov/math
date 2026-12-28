import DerivationLines1636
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
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

/-- Projections from a candidate domain, separating all its elements. -/
structure View (R' : Ring V) (Y d I : V.obj) (μ : V.obj → V.obj → V.obj → V.obj)
    (φ : V.obj → V.obj → Point R'.G) : Prop where
  zero : V.mem d Y
  tern : Equations.Ternary V μ
  mul : OnSet V Y (μ V.empty)
  add : OnSet V Y (μ V.one)
  inv : OnSet V Y (μ V.two)
  atZero : ∀ ⦃i⦄, V.mem i I → φ i d = 1
  atAdd : ∀ ⦃i x y⦄, V.mem i I → V.mem x Y → V.mem y Y →
    φ i (μ V.one x y) = φ i x * φ i y
  atInv : ∀ ⦃i x y⦄, V.mem i I → V.mem x Y → V.mem y Y →
    φ i (μ V.two x y) = (φ i x)⁻¹
  atMul : ∀ ⦃i x y⦄, V.mem i I → V.mem x Y → V.mem y Y →
    φ i (μ V.empty x y) = R'.br (φ i x) (φ i y)
  ext : ∀ ⦃x y⦄, V.mem x Y → V.mem y Y → (∀ i, V.mem i I → φ i x = φ i y) → x = y

namespace View
variable {R' : Ring V} {φ : V.obj → V.obj → Point R'.G}
variable (c' : View R' Y d I μ φ)
include c'

theorem minus (hx : V.mem x Y) (hy : V.mem y Y) : μ V.two x y = μ V.two x x := by
  apply c'.ext (c'.inv hx hy) (c'.inv hx hx)
  intro i t
  rw [c'.atInv t hx hy,c'.atInv t hx hx]

theorem add_assoc : Assoc V Y (μ V.one) := by
  intro x y z a b c
  apply c'.ext (c'.add (c'.add a b) c) (c'.add a (c'.add b c))
  intro i t
  rw [c'.atAdd t (c'.add a b) c,c'.atAdd t a b,c'.atAdd t a (c'.add b c),c'.atAdd t b c,mul_assoc]

theorem add_comm (a : V.mem x Y) (b : V.mem y Y) : μ V.one x y = μ V.one y x := by
  apply c'.ext (c'.add a b) (c'.add b a)
  intro i t
  rw [c'.atAdd t a b,c'.atAdd t b a]
  exact Point.ext (R'.comm _ _ (φ i x).mem (φ i y).mem)

theorem add_zero (a : V.mem x Y) : μ V.one x d = x := by
  apply c'.ext (c'.add a c'.zero) a
  intro i t
  rw [c'.atAdd t a c'.zero,c'.atZero t,mul_one]

theorem add_inv (a : V.mem x Y) : μ V.one x (μ V.two x x) = d := by
  apply c'.ext (c'.add a (c'.inv a a)) c'.zero
  intro i t
  rw [c'.atAdd t a (c'.inv a a),c'.atInv t a a,c'.atZero t,mul_inv_cancel]
end View

end Derivation
end Interval
end IU1636.Relative
