import AlternationNine1636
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
namespace Alternation
open Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

variable {T' : Type}
def sx (m : T' → T' → T') (x z t : Nine T') := m (m x.a z.c) t.w
def sy (m : T' → T' → T') (x z t : Nine T') := m (m x.a' z.c') t.w'

namespace GroupCase
variable (m : T' → T' → T')
def zero (x y : Nine T') :=
  m x.a y.d = m y.d x.a ∧ m x.a' y.d = m y.d x.a'
def one (y z : Nine T') :=
  m z.c y.d = m y.d z.c ∧ m z.c' y.d = m y.d z.c' ∧
  m z.w y.d = m y.d (m z.w z.m) ∧ m z.w' y.d = m y.d (m z.w' z.m')
def test (x z t : Nine T') :=
  m (sx m x z t) (sy m x z t) = m (sy m x z t) (sx m x z t) ∧
  m (m (sx m x z t) t.m) (m (sy m x z t) t.m') ≠ m (m (sy m x z t) t.m') (m (sx m x z t) t.m)

theorem impossible {X : Type} [Group X] {x y z t : Nine X}
    (a : zero (· * ·) x y) (c : one (· * ·) y z) (w : one (· * ·) y t) :
    ¬ test (· * ·) x z t := by
  intro h
  unfold zero at a
  unfold one at c w
  dsimp only at a c w
  have u : sx (· * ·) x z t * y.d = y.d * (sx (· * ·) x z t * t.m) := by
    unfold sx
    dsimp only
    rw [mul_assoc,w.2.2.1,←mul_assoc,mul_assoc x.a,c.1,←mul_assoc x.a y.d,a.1]
    simp only [mul_assoc]
  have v : sy (· * ·) x z t * y.d = y.d * (sy (· * ·) x z t * t.m') := by
    unfold sy
    dsimp only
    rw [mul_assoc,w.2.2.2,←mul_assoc,mul_assoc x.a',c.2.1,←mul_assoc x.a' y.d,a.2]
    simp only [mul_assoc]
  have r := congrArg (fun k => k * y.d) h.1
  dsimp only at r
  rw [mul_assoc,v,←mul_assoc,u,mul_assoc,mul_assoc (sy _ _ _ _),u,←mul_assoc (sy _ _ _ _),v] at r
  simp only [mul_assoc] at r
  apply h.2
  simpa only [mul_assoc] using mul_left_cancel r
end GroupCase

namespace LieCase
variable (m b : T' → T' → T') (o : T')
def zero (x y : Nine T') :=
  b x.a y.d = o ∧ b x.a' y.d = o
def one (y z : Nine T') :=
  b z.c y.d = o ∧ b z.c' y.d = o ∧ b z.w y.d = z.m ∧ b z.w' y.d = z.m'
def test (x z t : Nine T') :=
  b (sx m x z t) (sy m x z t) = o ∧
    m (b t.m (sy m x z t)) (b (sx m x z t) t.m') ≠ o

theorem impossible (S' : Derivation.Ring V) {x y z t : Nine (Point S'.G)}
    (a : zero S'.br 1 x y) (c : one S'.br 1 y z) (w : one S'.br 1 y t) :
    ¬ test (· * ·) S'.br 1 x z t := by
  intro h
  have u : S'.br (sx (· * ·) x z t) y.d = t.m := by
    unfold sx
    dsimp only
    rw [S'.addL,S'.addL,a.1,c.1,w.2.2.1,one_mul,one_mul]
  have v : S'.br (sy (· * ·) x z t) y.d = t.m' := by
    unfold sy
    dsimp only
    rw [S'.addL,S'.addL,a.2,c.2.1,w.2.2.2,one_mul,one_mul]
  have l := S'.jacobi (sx (· * ·) x z t) (sy (· * ·) x z t) y.d
  rw [v,h.1,S'.zeroL,u,one_mul] at l
  exact h.2 ((congrArg (fun a => S'.br t.m (sy (· * ·) x z t) * a) l).trans (S'.anti _ _))
end LieCase

end Alternation
end Interval
end IU1636.Relative
