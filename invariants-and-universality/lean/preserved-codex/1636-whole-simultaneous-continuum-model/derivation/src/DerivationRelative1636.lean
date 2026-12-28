import DerivationMinimum1636
import DerivationCode1636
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
namespace Derivation
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

theorem realized (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧
      (((((Core M.toSets ∧ BorelHosts.BinaryFace M.toSets) ∧ Language.Negative M.toSets) ∧
        Expansion.NegativeAssoc M.toSets) ∧ Nil.Positive M.toSets) ∧ Conjugation.Negative M.toSets) ∧
        Derivation.Negative M.toSets := by
  obtain ⟨M,n,T,D,t,a,y,g,l⟩ := w.quotient
  exact ⟨M,n,⟨⟨⟨⟨⟨⟨⟨T,t⟩,tables a,ladders l,y⟩,BorelHosts.binary_face y⟩,Language.negative g t⟩,
    Expansion.negative g t⟩,Nil.positive a⟩,Conjugation.negative g t⟩,negative g t⟩

theorem con_derivation (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence lieCode.test) := by
  obtain ⟨M,_,v⟩ := realized (named_stages h)
  exact (Syntax.con_sentence lieCode).mpr ⟨M,v⟩

end Derivation
end Interval
end IU1636.Relative
