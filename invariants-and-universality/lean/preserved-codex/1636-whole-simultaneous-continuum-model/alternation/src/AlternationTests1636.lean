import AlternationTasks1636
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

variable (s : Letters G)
theorem unmarked (hk : V.mem k V.omegaTwo) (jk : V.mem j k) (ij : V.mem i j)
    (w : Uniform V F i j k) :
    Null s (action s (combined s F s.b i j k) (combined s F s.c i j k)) := by
  apply s.clean
  intro r hr
  have t := (inf_two V).1.1
  have hj := t.1 _ hk _ jk
  rw [encoded,encoded]
  by_cases a : V.mem i r
  · by_cases b : V.mem r j
    · have l := w r ((V.mem_succ _ _).mpr (.inl b)) ((V.mem_succ _ _).mpr (.inl a))
      left
      simp [a,b,l]
    by_cases c : V.mem r k ∧ V.atPair F r k
    · left; simp only [a,b,c,not_true_eq_false,not_false_eq_true,ite_true,ite_false,one_mul,mul_one,and_self]
    right
    simp only [a,b,c,not_true_eq_false,not_false_eq_true,ite_true,ite_false,one_mul,and_self]
  have b : V.mem r j := by
    rcases t.2.2 _ _ (t.1 _ hj _ ij) hr with rfl|p|p
    · exact ij
    · exact (a p).elim
    exact t.2.1 _ hj _ ij _ p
  by_cases c : V.mem r k ∧ V.atPair F r k
  · left; simp only [a,b,c,not_true_eq_false,not_false_eq_true,ite_true,ite_false,mul_one,and_self]
  right
  simp only [a,b,c,not_true_eq_false,not_false_eq_true,ite_true,ite_false,mul_one,and_self]

theorem left_pulse (F i j k : V.obj) :
    action s ((mark s s.b).val k) (combined s F s.c i j k) =
      impulse k (s.br s.markB s.c) := by
  funext z
  let c := combined s F s.c i j k z
  change Quad.act s.toCubic (Quad.marked (spike k s.markB z)) c =
    Quad.marked (spike k (s.br s.markB s.c) z)
  refine Quad.eq ?_ (s.zero _) (s.zero _) (s.zero _)
  change s.br (spike k s.markB z) (combined s F s.c i j k z).x = _
  rw [plain]
  by_cases t : k = z
  · simp only [spike,t,ite_true]
  simp only [spike,t,ite_false,s.zero]

theorem right_pulse (F i j k : V.obj) :
    action s (combined s F s.b i j k) ((mark s s.c).val k) =
      impulse k (s.br s.b s.markC) := by
  funext z
  let c := combined s F s.b i j k z
  change Quad.act s.toCubic c (Quad.marked (spike k s.markC z)) =
    Quad.marked (spike k (s.br s.b s.markC) z)
  refine Quad.eq ?_ (s.trivial _) (s.trivial _) (s.trivial _)
  change s.br (combined s F s.b i j k z).x (spike k s.markC z) = _
  rw [plain]
  by_cases t : k = z
  · simp only [spike,t,ite_true]
  simp only [spike,t,ite_false,s.trivial]

theorem lie_observation (F i j : V.obj) (a : V.mem k V.omegaTwo) :
    ¬ Null s (action s ((mark s s.b).val k) (combined s F s.c i j k) *
      action s (combined s F s.b i j k) ((mark s s.c).val k)) := by
  rw [left_pulse,right_pulse]
  intro n
  apply s.marked a
  apply n.congr
  intro r _
  have h (x y : Point G) : spike k x r * spike k y r = spike k (x*y) r := by
    unfold spike
    split <;> simp
  exact Quad.eq (h _ _) (one_mul _) (one_mul _) (one_mul _)

end Alternation
end Interval
end IU1636.Relative
