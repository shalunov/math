import ExpansionMinimum1636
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
namespace Expansion
open Multiplication Language
open IU16410 (Sets)
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

open IU1634.Syntax
set_option maxHeartbeats 90000000
set_option maxRecDepth 24000

def negativeCode : Code (fun M _ => NegativeAssoc M) := by
  unfold NegativeAssoc Ground Field Alphabet Exact Covers FailsTriple Fits Chart Laws run
    Language.Family Language.Hom Language.Semigroup Language.Table Language.Satisfies Language.Valid Language.Cmd Language.Reads Language.Step Sets.productAt Sets.Product
    Sets.two Sets.one Sets.succ Sets.Next Sets.Card Sets.Ordinal Sets.isTrans Sets.sub
    Sets.AtMost Sets.Equinum Sets.InjOn Sets.Onto Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def expansionCode : Code (fun M _ =>
    ((Core M ∧ BorelHosts.BinaryFace M) ∧ Language.Negative M) ∧ NegativeAssoc M) :=
  Language.intervalCode.both negativeCode

theorem realized (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧
      ((Core M.toSets ∧ BorelHosts.BinaryFace M.toSets) ∧ Language.Negative M.toSets) ∧
      NegativeAssoc M.toSets := by
  obtain ⟨M,n,T,D,t,a,y,g,l⟩ := w.quotient
  exact ⟨M,n,⟨⟨⟨⟨T,t⟩,tables a,ladders l,y⟩,BorelHosts.binary_face y⟩,Language.negative g t⟩,
    negative g t⟩

theorem con_multiplicative (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence expansionCode.test) := by
  obtain ⟨M,_,v⟩ := realized (named_stages h)
  exact (Syntax.con_sentence expansionCode).mpr ⟨M,v⟩

end Expansion
end Interval
end IU1636.Relative
