import AlternationGroupCase1636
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

theorem eq_val (x y : Point G) : x.v = y.v ↔ x = y := ⟨Point.ext,congrArg Point.v⟩
namespace GroupCase
open Conjugation (code atPoint)
variable (G : GroupCode V) (x y z t : Nine (Point G))

theorem zero_read :
    (checks V).zero (code G) (render x) (render y) ↔ zero (· * ·) x y := by
  simp only [checks,render,unpack_encode,zero,Nine.map,atPoint,eq_val]

theorem one_read :
    (checks V).one (code G) (render y) (render z) ↔ one (· * ·) y z := by
  simp only [checks,render,unpack_encode,one,Nine.map,atPoint,eq_val]

theorem test_read :
    (checks V).test (code G) (render x) (render z) (render t) ↔ test (· * ·) x z t := by
  simp only [checks,render,unpack_encode,test,sx,sy,Nine.map,atPoint,Ne,eq_val]

theorem tuples : (checks V).tuples (code G) = nine V G.carrier := by
  simp only [checks,code,obj,π₀_pair]

theorem excludes : (checks V).Excludes (code G) := by
  intro x y z t a b c d
  rw [tuples] at a b c d
  obtain ⟨x,rfl⟩ := parse a
  obtain ⟨y,rfl⟩ := parse b
  obtain ⟨z,rfl⟩ := parse c
  obtain ⟨t,rfl⟩ := parse d
  rw [zero_read,one_read,one_read,test_read]
  exact impossible
end GroupCase

end Alternation
end Interval
end IU1636.Relative
