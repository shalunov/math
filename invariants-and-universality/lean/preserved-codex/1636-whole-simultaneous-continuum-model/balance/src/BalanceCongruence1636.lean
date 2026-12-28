import BalanceEquivalent1636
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

variable {s : Letters G} {x y z : Seq G}

def MultiplicativeLaw (s : Letters G) := ∀ x y, s.br x y = x*y*x⁻¹*y⁻¹
def AdditiveLaw (_s : Letters G) := ∀ x y : Point G, x*y = y*x
def Sorts (s : Letters G) := MultiplicativeLaw s ∨ AdditiveLaw s

theorem AdditiveLaw.comm (h : AdditiveLaw s) (x y : Seq G) : x*y = y*x := by
  funext i
  exact Quad.eq (h (x i).x (y i).x) (h (x i).y (y i).y)
    (h (x i).u (y i).u) (h (x i).v (y i).v)

theorem MultiplicativeLaw.formula (h : MultiplicativeLaw s) (x y : Seq G) :
    action s x y = x*y*x⁻¹*y⁻¹ := by
  funext i
  exact Quad.eq (h (x i).x (y i).x) (h (x i).y (y i).y)
    (h (x i).u (y i).u) (h (x i).v (y i).v)

namespace Eqn

theorem left (p : Eqn s (sectionAt G A) (sectionAt G B)) (k : Sorts s) (u : Eligible s z) :
    Eqn s (z * sectionAt G A) (z * sectionAt G B) := by
  rcases k with h|h
  · have a := Null.inv (u.on_pair p)
    rw [flip,h.formula] at a
    have b := a.mul p
    rw [inv_mul_cancel_right] at b
    unfold Eqn
    rw [mul_inv_rev]
    simpa only [mul_assoc] using b
  rw [h.comm z,h.comm z]
  exact p.right z

theorem inv (p : Eqn s (sectionAt G A) (sectionAt G B)) (k : Sorts s)
    (h : Eligible s (sectionAt G A)) : Eqn s (sectionAt G A)⁻¹ (sectionAt G B)⁻¹ := by
  have a := ((p.left k h.inv).right (sectionAt G B)⁻¹).symm
  rw [inv_mul_cancel,one_mul,mul_inv_cancel_right] at a
  exact a

theorem mul (p : Eqn s (sectionAt G A) (sectionAt G B))
    (q : Eqn s (sectionAt G X) (sectionAt G Y)) (k : Sorts s)
    (h : Eligible s (sectionAt G B)) :
    Eqn s (sectionAt G A * sectionAt G X) (sectionAt G B * sectionAt G Y) :=
  (p.right _).trans (q.left k h)

theorem act_left (p : Eqn s (sectionAt G A) (sectionAt G B)) (k : AdditiveLaw s)
    (u : Eligible s z) : Eqn s (action s (sectionAt G A) z) (action s (sectionAt G B) z) := by
  apply (u.on_pair p).congr
  intro i _
  have e (x y z) : s.br (x*y⁻¹) z = s.br x z * (s.br y z)⁻¹ := by
    rw [s.step _ _ _ (k _ _),s.neg,k]
  exact Quad.eq (e (sectionAt G A i).x (sectionAt G B i).x (z i).x)
    (e (sectionAt G A i).y (sectionAt G B i).y (z i).y)
    (e (sectionAt G A i).u (sectionAt G B i).u (z i).u)
    (e (sectionAt G A i).v (sectionAt G B i).v (z i).v)

theorem act (p : Eqn s (sectionAt G A) (sectionAt G B))
    (q : Eqn s (sectionAt G X) (sectionAt G Y)) (k : AdditiveLaw s)
    (h : Eligible s (sectionAt G B)) (w : Eligible s (sectionAt G X)) :
    Eqn s (action s (sectionAt G A) (sectionAt G X)) (action s (sectionAt G B) (sectionAt G Y)) := by
  apply (p.act_left k w).trans
  have a := Null.inv (q.act_left k h)
  rw [mul_inv_rev,k.comm,inv_inv] at a
  unfold Eqn
  rw [←flip (s:=s) (sectionAt G X),←flip (s:=s) (sectionAt G Y),inv_inv]
  exact a
end Eqn

end Balance
end Interval
end IU1636.Relative
