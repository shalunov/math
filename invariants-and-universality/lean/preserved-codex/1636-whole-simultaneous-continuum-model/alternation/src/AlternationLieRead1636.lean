import AlternationGroupRead1636
import AlternationLieCase1636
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
variable (S' : Ring V)
theorem read_add (x y : Point S'.G) :
    mul V (π₀ V S'.code) x.v y.v = (x*y).v := by
  rw [Ring.code,datum,π₀_pair]
  exact Conjugation.atPoint S'.G x y

theorem read_br (x y : Point S'.G) :
    Derivation.bracket V S'.code x.v y.v = (S'.br x y).v := S'.read x.mem y.mem

theorem read_zero : arg V S'.code = (1 : Point S'.G).v := by
  rw [Ring.code,datum,arg,π₁_pair,π₀_pair]
  rfl

variable (x y z t : Nine (Point S'.G))
theorem zero_read :
    (checks V).zero S'.code (render x) (render y) ↔ zero S'.br 1 x y := by
  simp only [checks,render,unpack_encode,zero,Nine.map,read_br,read_zero,eq_val]

theorem one_read :
    (checks V).one S'.code (render y) (render z) ↔ one S'.br 1 y z := by
  simp only [checks,render,unpack_encode,one,Nine.map,read_br,read_zero,eq_val]

theorem test_read :
    (checks V).test S'.code (render x) (render z) (render t) ↔ test (· * ·) S'.br 1 x z t := by
  simp only [checks,render,unpack_encode,test,sx,sy,Nine.map,read_br,read_add,read_zero,Ne,eq_val]

theorem tuples : (checks V).tuples S'.code = nine V S'.space := by
  simp only [checks,Ring.code,datum,hard,π₀_pair]

theorem excludes : (checks V).Excludes S'.code := by
  intro x y z t a b c d
  rw [tuples] at a b c d
  obtain ⟨x,rfl⟩ := parse a
  obtain ⟨y,rfl⟩ := parse b
  obtain ⟨z,rfl⟩ := parse c
  obtain ⟨t,rfl⟩ := parse d
  rw [zero_read,one_read,one_read,test_read]
  exact impossible S'
end LieCase

end Alternation
end Interval
end IU1636.Relative
