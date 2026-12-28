import DiscreteCode1636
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

def Combined (M : Sets.{0}) :=
  ((((((Core M ∧ BorelHosts.BinaryFace M) ∧ Language.Negative M) ∧ Expansion.NegativeAssoc M) ∧
    Nil.Positive M) ∧ Alternation.GroupCase.Negative M ∧ Alternation.LieCase.Negative M) ∧
    Labelled.PositiveAssoc M ∧ Labelled.PositiveLie M) ∧ Additive M ∧ Cycles M

def sentence : Code (fun M _ => Combined M) :=
  Labelled.sentence.both (additiveCode.both cyclesCode)

theorem realized (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Combined M.toSets := by
  obtain ⟨M,n,h⟩ := Labelled.realized w
  exact ⟨M,n,h,additive M,cycles M⟩

theorem con_unary_cycles (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence sentence.test) := by
  obtain ⟨M,_,a⟩ := realized (named_stages h)
  exact (Syntax.con_sentence sentence).mpr ⟨M,a⟩

end Discrete
end Interval
end IU1636.Relative
