import AlternationGroupCode1636
import AlternationLieCode1636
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

open IU1634.Syntax

def simultaneous : Code (fun M _ =>
    ((((Core M ∧ BorelHosts.BinaryFace M) ∧ Language.Negative M) ∧ Expansion.NegativeAssoc M) ∧
       Nil.Positive M) ∧ GroupCase.Negative M ∧ LieCase.Negative M) :=
  Nil.nilCode.both (groupCode.both lieCode)

theorem realized (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧
      ((((Core M.toSets ∧ BorelHosts.BinaryFace M.toSets) ∧ Language.Negative M.toSets) ∧
       Expansion.NegativeAssoc M.toSets) ∧ Nil.Positive M.toSets) ∧
       GroupCase.Negative M.toSets ∧ LieCase.Negative M.toSets := by
  obtain ⟨M,n,T,D,t,a,y,g,l⟩ := w.quotient
  exact ⟨M,n,⟨⟨⟨⟨⟨⟨T,t⟩,tables a,ladders l,y⟩,BorelHosts.binary_face y⟩,Language.negative g t⟩,
    Expansion.negative g t⟩,Nil.positive a⟩,GroupCase.negative g t,LieCase.negative g t⟩

theorem con_negative_varieties (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence simultaneous.test) := by
  obtain ⟨M,_,v⟩ := realized (named_stages h)
  exact (Syntax.con_sentence simultaneous).mpr ⟨M,v⟩

end Alternation
end Interval
end IU1636.Relative
