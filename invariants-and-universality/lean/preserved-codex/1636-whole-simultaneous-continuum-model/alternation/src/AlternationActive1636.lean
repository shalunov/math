import AlternationLieRead1636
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

variable {s : Letters G} {G' : GroupCode V} {D' : V.obj → Point G'}
    {op : Point G' → Point G' → Point G'}

def Loaded (s : Letters G) (F X : V.obj) :=
  ∀ l ∈ roster s F, ∀ i, V.mem i V.omegaTwo → V.mem (l.row i) X

theorem stock (s : Letters G) (F : V.obj) :
    ∃ A, Loaded s F A ∧ (∀ x, V.mem x A → Legal s x) ∧ V.AtMost A V.omegaTwo :=
  cover (roster s F)

theorem Loaded.extend (p : Loaded s F A) (h : V.sub A X) : Loaded s F X :=
  fun _ l _ i => h _ (p _ l _ i)

structure Active (s : Letters G) (F X : V.obj) (D' : V.obj → Point G') (i : V.obj)
    (x : Nine (Point G')) : Prop where
  a : Realizes s X D' ((early s s.b).val i) x.a
  a' : Realizes s X D' ((early s s.c).val i) x.a'
  c : Realizes s X D' ((middle s s.b).val i) x.c
  c' : Realizes s X D' ((middle s s.c).val i) x.c'
  w : Realizes s X D' ((finalRole s F s.b).val i) x.w
  w' : Realizes s X D' ((finalRole s F s.c).val i) x.w'
  m : Realizes s X D' ((mark s s.b).val i) x.m
  m' : Realizes s X D' ((mark s s.c).val i) x.m'
  d : Realizes s X D' ((control s).val i) x.d

theorem Loaded.active (p : Loaded s F X) (D' : V.obj → Point G') (hi : V.mem i V.omegaTwo) :
    Active s F X D' i (readRow s F D' i) := by
  constructor <;> apply row_read <;> exact p _ (by simp [roster]) _ hi

namespace Active
variable {x y z t : Nine (Point G')} (g : HasOps s X D' op)
include g
theorem one (a : Active s F X D' i x) (b : Active s F X D' j y) (l : V.mem i j) :
    op x.a y.d = 1 ∧ op x.a' y.d = 1 := by
  constructor
  · exact (g.zero (g.br a.a b.d)).mpr (by rw [first_task _ _ l];exact Null.unit _)
  exact (g.zero (g.br a.a' b.d)).mpr (by rw [first_task _ _ l];exact Null.unit _)

theorem two (a : Active s F X D' i y) (b : Active s F X D' j z)
    (hj : V.mem j V.omegaTwo) (l : V.mem i j) (u : V.atPair F i j) :
    op z.c y.d = 1 ∧ op z.c' y.d = 1 ∧ op z.w y.d = z.m ∧ op z.w' y.d = z.m' := by
  refine ⟨?_,?_,(g.equal (g.br b.w a.d) b.m).mpr (third_task s F _ hj l u),
    (g.equal (g.br b.w' a.d) b.m').mpr (third_task s F _ hj l u)⟩
  · exact (g.zero (g.br b.c a.d)).mpr (by rw [second_task _ _ l];exact Null.unit _)
  exact (g.zero (g.br b.c' a.d)).mpr (by rw [second_task _ _ l];exact Null.unit _)

theorem ab (a : Active s F X D' i x) (b : Active s F X D' j z) (c : Active s F X D' k t) :
    Realizes s X D' (combined s F s.b i j k) (sx (· * ·) x z t) ∧
    Realizes s X D' (combined s F s.c i j k) (sy (· * ·) x z t) :=
  ⟨g.prod (g.prod a.a b.c) c.w,g.prod (g.prod a.a' b.c') c.w'⟩
end Active

end Alternation
end Interval
end IU1636.Relative
