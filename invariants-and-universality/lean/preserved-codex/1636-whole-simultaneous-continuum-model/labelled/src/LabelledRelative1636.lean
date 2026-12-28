import LabelledAssocCode1636
import LabelledLieCode1636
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
namespace Labelled
open Quadratic
open Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {g : V.obj}
variable {α β : V.obj → V.obj} {γ : V.obj → V.obj → V.obj}
variable {δ : V.obj → V.obj → V.obj} {β' : V.obj → V.obj}
variable {C' : Layout P X Y}
variable {R' : Free P}
variable {lie : Bool} {G': Space s}
variable {D' : Layout Q (Tags V) V.omegaTwo}

open IU1634.Syntax

def sentence : Code (fun M _ =>
    (((((Core M ∧ BorelHosts.BinaryFace M) ∧ Language.Negative M) ∧ Expansion.NegativeAssoc M) ∧
      Nil.Positive M) ∧ Alternation.GroupCase.Negative M ∧ Alternation.LieCase.Negative M) ∧
    PositiveAssoc M ∧ PositiveLie M) :=
  Alternation.simultaneous.both (codeAssoc.both codeLie)

theorem realized (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧
      (((((Core M.toSets ∧ BorelHosts.BinaryFace M.toSets) ∧ Language.Negative M.toSets) ∧
        Expansion.NegativeAssoc M.toSets) ∧ Nil.Positive M.toSets) ∧
        Alternation.GroupCase.Negative M.toSets ∧ Alternation.LieCase.Negative M.toSets) ∧
      PositiveAssoc M.toSets ∧ PositiveLie M.toSets := by
  obtain ⟨M,n,T,D,t,a,y,g,l⟩ := w.quotient
  exact ⟨M,n,⟨⟨⟨⟨⟨⟨⟨T,t⟩,tables a,ladders l,y⟩,BorelHosts.binary_face y⟩,Language.negative g t⟩,
    Expansion.negative g t⟩,Nil.positive a⟩,Alternation.GroupCase.negative g t,
    Alternation.LieCase.negative g t⟩,positiveAssoc a t.1,positiveLie a t.1⟩

theorem con_field_varieties (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence sentence.test) := by
  obtain ⟨M,_,v⟩ := realized (named_stages h)
  exact (Syntax.con_sentence sentence).mpr ⟨M,v⟩

end Labelled
end Interval
end IU1636.Relative
