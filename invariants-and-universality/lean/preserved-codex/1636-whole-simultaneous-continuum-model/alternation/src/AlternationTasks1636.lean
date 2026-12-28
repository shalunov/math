import AlternationRows1636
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

variable (s : Letters G) (F : V.obj)

theorem inactive (m p : Point G) (b : Switch V) (h : ¬b.bit i j) :
    action s (played s p b m |>.val i) ((control s).val j) = impulse j (s.br p s.a) := by
  funext t
  by_cases e : j = t
  · subst t
    change Quad.act s.toCubic (Quad.placed p (if b.bit i j then m else 1))
      (if j = j then Quad.control s else 1) = Quad.marked (if j = j then s.br p s.a else 1)
    rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_right h]
    exact Quad.eq rfl (s.zero _) (s.trivial _) (s.zero _)
  change Quad.act s.toCubic _ (if j = t then Quad.control s else 1) =
    Quad.marked (if j = t then s.br p s.a else 1)
  rw [ite_eq_right e,ite_eq_right e]
  exact Quad.eq (s.trivial _) (s.trivial _) (s.trivial _) (s.trivial _)

theorem unprimed (m : Point G) (b : Switch V) (h : ¬b.bit i j) :
    action s ((played s 1 b m).val i) ((control s).val j) = 1 := by
  rw [inactive s m 1 b h,s.zero]
  funext t
  change Quad.marked (if j = t then 1 else 1) = 1
  simp only [ite_self]
  rfl

theorem first_task (m : Point G) (l : V.mem i j) :
    action s ((early s m).val i) ((control s).val j) = 1 :=
  unprimed _ _ _ (not_not.mpr l)

theorem second_task (m : Point G) (l : V.mem i j) :
    action s ((middle s m).val j) ((control s).val i) = 1 :=
  unprimed _ _ _ (not_not.mpr l)

theorem third_task (m : Point G) (hj : V.mem j V.omegaTwo) (l : V.mem i j) (u : V.atPair F i j) :
    Eqn s (action s ((finalRole s F m).val j) ((control s).val i)) ((mark s m).val j) := by
  rw [finalRole,inactive s m m (last V F) (i:=j) (j:=i) (not_not.mpr ⟨l,u⟩)]
  exact s.move_mark ((inf_two V).1.1.1 _ hj _ l) hj (s.pair _ _) (s.repeated _ _)

abbrev combined (m : Point G) (i j k : V.obj) :=
  (early s m).val i * (middle s m).val j * (finalRole s F m).val k

theorem plain (m : Point G) (i j k t : V.obj) : (combined s F m i j k t).x = m := by
  change (1 : Point G)*1*m = m
  rw [one_mul,one_mul]

theorem encoded (m : Point G) (i j k t : V.obj) :
    combined s F m i j k t = Quad.placed m
      (((if ¬V.mem i t then m else 1)*(if ¬V.mem t j then m else 1))*
        (if ¬(V.mem t k ∧ V.atPair F t k) then m else 1)) := by
  refine Quad.eq (plain s F m i j k t) ?_ (plain s F m i j k t) ?_
  all_goals
    change ((if (low V).bit i t then m else 1)*(if (high V).bit j t then m else 1))*(if (last V F).bit k t then m else 1) = _
    simp only [low,high,last]
    congr 4

end Alternation
end Interval
end IU1636.Relative
