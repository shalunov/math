import DiscreteCycles1636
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
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}
variable {P' : Words V A}
variable {μ : V.obj → V.obj → V.obj}
variable {s N : V.obj}

open IU1634.Syntax
set_option maxHeartbeats 120000000
set_option maxRecDepth 24000

def additiveCode : Code (fun V _ => Additive V) := by
  unfold Additive Accepts AbelianOn StandardAbelian Conjugation.GroupOn Language.Hom Language.Table
    Standard Unary PairOp Bits Test Sigma id
    Sets.productAt Sets.Product Sets.AtMost Sets.InjOn Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def cyclesCode : Code (fun V _ => Cycles V) := by
  unfold Cycles Diagram Total Listed Bundle Placed Commutes Preserves AbelianOn StandardAbelian
    Conjugation.GroupOn Language.Table Standard Unary PairOp Bits Test Sigma id
    Sets.productAt Sets.Product Sets.AtMost Sets.InjOn Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

end Discrete
end Interval
end IU1636.Relative
