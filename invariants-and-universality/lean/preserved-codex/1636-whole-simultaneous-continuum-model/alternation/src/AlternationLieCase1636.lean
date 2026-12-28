import AlternationHorn1636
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

set_option maxHeartbeats 11000000
namespace LieCase
def checks (V : ZFCModel.{0}) : TestsAt V where
  tuples H := nine V (hard V H)
  zero H x y := zero (Derivation.bracket V H) (arg V H) (unpack V x) (unpack V y)
  one H y z := one (Derivation.bracket V H) (arg V H) (unpack V y) (unpack V z)
  test H x z t := test (mul V (π₀ V H)) (Derivation.bracket V H) (arg V H) (unpack V x) (unpack V z) (unpack V t)
  dom := by
    intro _ _ _ h
    exact nineDF V (hardDF V h)
  d0 := by
    intro _ _ _ _ _ h x y
    unfold zero unpack Derivation.bracket P₀ Z₀ Z₁ W₀ U₀ c₀ c₁ c₂ hard soft arg res
    dsimp only
    repeat first | assumption | apply DP.both | apply DP.eq | apply DF.ordered | apply DF.ev | apply fieldDF V false | apply fieldDF V true
  d1 := by
    intro _ _ _ _ _ h y z
    unfold one unpack Derivation.bracket P₀ Z₀ Z₁ W₀ U₀ c₀ c₁ c₂ hard soft arg res
    dsimp only
    repeat first | assumption | apply DP.both | apply DP.eq | apply DF.ordered | apply DF.ev | apply fieldDF V false | apply fieldDF V true
  d2 := by
    intro _ _ _ _ _ _ h x z t
    unfold test sx sy unpack mul Derivation.bracket P₀ Z₀ Z₁ W₀ U₀ c₀ c₁ c₂ hard soft arg res
    dsimp only
    unfold Ne
    repeat first | assumption | apply DP.both | apply DP.neg | apply DP.eq | apply DF.ordered | apply DF.ev | apply fieldDF V false | apply fieldDF V true
end LieCase

end Alternation
end Interval
end IU1636.Relative
