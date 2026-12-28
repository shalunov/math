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

namespace LieCase
open Derivation (Ring)
variable {s : Letters G} {S' : Ring V} {D' : V.obj → Point S'.G}

theorem seen (g : HasOps s X D' S'.br) (p : Loaded s F X) :
    (checks V).Seen S'.code F (fun i => render (readRow s F D' i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i _
    rw [tuples]
    exact in_nine _
  · intro i j hj ij
    have a := p.active D' ((inf_two V).1.1.1 _ hj _ ij)
    have b := p.active D' hj
    exact ⟨fun _ => (zero_read S' _ _).mpr (Active.one g a b ij),
      fun u => (one_read S' _ _).mpr (Active.two g a b hj ij u)⟩
  intro i j k hk jk ij u
  have hj := (inf_two V).1.1.1 _ hk _ jk
  have t := p.active D' hk
  obtain ⟨x,y⟩ := Active.ab g (p.active D' ((inf_two V).1.1.1 _ hj _ ij)) (p.active D' hj) t
  apply (test_read S' _ _ _).mpr
  exact ⟨(g.zero (g.br x y)).mpr (unmarked s hk jk ij u),
    fun h => lie_observation s F i j hk ((g.zero (g.prod (g.br t.m y) (g.br x t.m'))).mp h)⟩
end LieCase

end Alternation
end Interval
end IU1636.Relative
