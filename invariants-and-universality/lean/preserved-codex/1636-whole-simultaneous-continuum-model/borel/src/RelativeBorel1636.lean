import UniversalBorel1636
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
namespace BorelHosts
open IU1634.Native.Palette (pair_of)
open Syntax.LMSW (Square Algebra ClosedSet agrees)
variable {U W F L M H : V.obj}

open IU16410 (Sets)
open IU1634.Syntax
open IU1634.Syntax.LMSW (Product ClosedSet agrees)

set_option maxHeartbeats 15000000
set_option maxRecDepth 7000

def binaryCode : Code (fun M _ => BinaryFace M) := by
  unfold BinaryFace
  apply Code.both
  · unfold Kunen Rectangles Product Sets.sub Sets.AtMost Sets.InjOn Sets.Map Sets.atPair
      Sets.ordered Sets.singleton
    quote1634
  unfold Product Square LMSW.Sigma LMSW.Borel ClosedSet agrees Relation Algebra
    Sets.sub Sets.AtMost Sets.InjOn Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def combined : Code (fun M _ => Core M ∧ BinaryFace M) :=
  coreCode.both binaryCode

theorem on_quotient (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Core M.toSets ∧ BinaryFace M.toSets := by
  obtain ⟨M,n,T,D,t,a,y,_,l⟩ := w.quotient
  exact ⟨M,n,⟨⟨T,t⟩,tables a,ladders l,y⟩,binary_face y⟩

theorem con_borel_binary (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence combined.test) := by
  obtain ⟨M,_,v⟩ := on_quotient (named_stages h)
  exact (Syntax.con_sentence combined).mpr ⟨M,v⟩

end BorelHosts
end IU1636.Relative
