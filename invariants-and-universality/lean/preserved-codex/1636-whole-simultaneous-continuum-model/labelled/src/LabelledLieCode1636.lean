import LabelledEmbeddings1636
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
set_option maxHeartbeats 150000000
set_option maxRecDepth 24000

def PositiveLie (V : Sets.{0}) :=
  ∀ K A B z e, Expansion.Field V K A B z e → V.AtMost K V.omegaTwo →
    ∀ L, Alphabet V K L → ∀ E, ¬Alternation.LieCase.Failure V K A B e L E → OneLie V K A B e L E

theorem positiveLie (w : Adec V) (h : V.Next V.omegaTwo T) : PositiveLie V.toSets := by
  intro K A B z e u b L a E n
  exact one_lie w h ⟨K,A,B,z,e,u⟩ b a n

def codeLie : Code (fun V _ => PositiveLie V) := by
  unfold PositiveLie OneLie Embeds Alternation.LieCase.Failure Derivation.Model Derivation.Lie Derivation.Bracket
    Derivation.Linear Conjugation.GroupOn
    Expansion.Field Expansion.Alphabet Expansion.Chart Expansion.run
    Language.Table Language.Satisfies Language.Valid Language.Cmd Language.Reads
    Language.Step Sets.productAt Sets.Product Sets.two Sets.one Sets.succ
    Sets.AtMost Sets.InjOn Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

end Labelled
end Interval
end IU1636.Relative
