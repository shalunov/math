import AlternationActive1636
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

namespace GroupCase
open scoped commutatorElement
variable {s : Letters G} {G' : GroupCode V} {D' : V.obj → Point G'} {x d : Point G'}

theorem commute (a : ⁅x,d⁆ = 1) : x*d = d*x := (commutatorElement_eq_one_iff_commute.mp a).eq
theorem prime (g : HasOps s X D' (fun x y => ⁅x,y⁆)) {r t : Seq G} {m : Point G'}
    (p : Realizes s X D' r x) (q : Realizes s X D' t d) (e : ⁅x,d⁆ = m) :
    x*d = d*(x*m) := by
  have a (i) (_h : V.mem i V.omegaTwo) : action s (action s r t) t i = (1 : Quad G) :=
    Quad.eq (s.repeated (r i).x (t i).x) (s.repeated (r i).y (t i).y)
      (s.repeated (r i).u (t i).u) (s.repeated (r i).v (t i).v)
  have b (i) (_h : V.mem i V.omegaTwo) : action s (action s r t) r i = (1 : Quad G) :=
    Quad.eq (s.once (r i).x (t i).x) (s.once (r i).y (t i).y)
      (s.once (r i).u (t i).u) (s.once (r i).v (t i).v)
  have u := commute ((g.equal (g.br (g.br p q) q) g.one).mpr (Eqn.of_eq s a))
  have v := commute ((g.equal (g.br (g.br p q) p) g.one).mpr (Eqn.of_eq s b))
  rw [←e,←v,←mul_assoc,←u,mul_assoc,commutatorElement_def]
  group

theorem seen (g : HasOps s X D' (fun x y => ⁅x,y⁆)) (p : Loaded s F X) :
    (checks V).Seen (Conjugation.code G') F (fun i => render (readRow s F D' i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i _
    rw [tuples]
    exact in_nine _
  · intro i j hj ij
    have a := p.active D' ((inf_two V).1.1.1 _ hj _ ij)
    have b := p.active D' hj
    obtain ⟨u,v⟩ := Active.one g a b ij
    refine ⟨fun _ => (zero_read G' _ _).mpr ⟨commute u,commute v⟩,fun l => ?_⟩
    obtain ⟨j,k,w,d⟩ := Active.two g a b hj ij l
    exact (one_read G' _ _).mpr ⟨commute j,commute k,prime g b.w a.d w,prime g b.w' a.d d⟩
  intro i j k hk jk ij u
  have hj := (inf_two V).1.1.1 _ hk _ jk
  have t := p.active D' hk
  obtain ⟨x,y⟩ := Active.ab g (p.active D' ((inf_two V).1.1.1 _ hj _ ij)) (p.active D' hj) t
  apply (test_read G' _ _ _).mpr
  exact ⟨commute ((g.zero (g.br x y)).mpr (unmarked s hk jk ij u)),
    fun h => group_observation s hk jk ij u ((g.zero (g.br (g.prod x t.m) (g.prod y t.m'))).mp
      (commutatorElement_eq_one_iff_commute.mpr h))⟩
end GroupCase

end Alternation
end Interval
end IU1636.Relative
