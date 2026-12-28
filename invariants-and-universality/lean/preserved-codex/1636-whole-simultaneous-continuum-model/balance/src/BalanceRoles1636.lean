import BalanceLayer1636
import BalanceGroup1636
import BalanceLie1636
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

/-- The three noncommuting letters live in the given algebra. -/
structure Letters (G : GroupCode V) extends Cubic G where
  a : Point G
  b : Point G
  c : Point G
  bad : br (br b c) a ≠ 1

namespace Letters
variable (s : Letters G)

abbrev markB := s.br s.b s.a
abbrev markC := s.br s.c s.a
abbrev basePair := s.br s.b s.c
abbrev triple := s.br s.basePair s.a

theorem once (x y : Point G) : s.br (s.br x y) x = 1 := by
  rw [←s.swap y x,s.neg,s.repeated,inv_one]

theorem observed : s.br s.markB s.c * s.br s.b s.markC ≠ 1 := by
  have a : s.br s.markB s.c = s.triple⁻¹ := by
    rw [markB,triple,basePair,s.rotate s.b s.a s.c,←s.swap s.b s.c,s.neg]
  have b : s.br s.b s.markC = s.triple⁻¹ := by rw [markC,triple,basePair,←s.swap (s.br s.c s.a),s.rotate s.b s.c s.a,s.rotate s.a s.b s.c]
  rw [a,b]
  intro h
  have w : s.triple * s.triple = 1 := by
    have p := congrArg Inv.inv h
    rwa [mul_inv_rev,inv_inv,inv_one] at p
  have e : s.triple * s.triple * s.triple = 1 := s.cube _ _ _
  rw [w,one_mul] at e
  exact s.bad e

theorem twice (x y : Point G) : s.br (x*x) (y*y) =
    (s.br x y * s.br x y) * (s.br x y * s.br x y) := by
  rw [s.step _ _ _ (s.comm (s.once _ _)).symm,←s.swap (y*y),
    s.step _ _ _ (s.comm (s.once _ _)).symm,mul_inv_rev,s.swap]

theorem same_square : s.br (s.br (s.b*s.b) (s.c*s.c)) s.a = s.triple := by
  have v := s.pair s.b s.c
  have e : s.triple * s.triple * s.triple = 1 := s.cube _ _ _
  rw [s.twice,s.product _ (s.add v v).1,s.product _ v.1]
  change (s.triple * s.triple) * (s.triple * s.triple) = s.triple
  rw [←mul_assoc,e,one_mul]

end Letters

end Balance
end Interval
end IU1636.Relative
