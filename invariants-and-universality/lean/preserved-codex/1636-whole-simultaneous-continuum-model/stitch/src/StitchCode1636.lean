import StitchReduction1636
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
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

open IU1634.Syntax
def groupCode : Code (fun M _ => PositiveGroup M) := by
  unfold PositiveGroup OneGroup Alternation.GroupCase.Failure Alternation.GroupCase.comm
    Conjugation.Book Conjugation.GroupOn Expansion.Chart Expansion.run Language.Hom
    Language.Table Language.Satisfies Language.Valid Language.Cmd Language.Reads
    Language.Step Sets.productAt Sets.Product Sets.two Sets.one Sets.succ Sets.AtMost
    Sets.InjOn Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def ringCode : Code (fun M _ => PositiveRing M) := by
  unfold PositiveRing Labelled.OneAssoc Labelled.Embeds Expansion.FailsTriple Expansion.Fits Expansion.Laws
    Expansion.Alphabet Expansion.Chart Expansion.run
    Language.Table Language.Satisfies Language.Valid Language.Cmd Language.Reads
    Language.Step Sets.productAt Sets.Product Sets.two Sets.one Sets.succ
    Sets.AtMost Sets.InjOn Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634
end Stitch
end Interval
end IU1636.Relative
