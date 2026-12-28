import OperationCycles1636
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
namespace Operation
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open FiniteForm (Axis Form Word Aligned Pool Input pooled feed)
open Discrete (Words Action)
variable {h g c b B₀ R₀ F₀ S₀ : V.obj}
open Network (Machine profile size src op Args)
open Discrete (Total AbelianOn Bundle Placed StandardAbelian)
variable {N O L₀ Λ Θ Γ η ξ φ μ υ : V.obj}
variable {D : Machine V A b} {r : Realization (G:=D.B.H) D.PP}
variable {n : V.obj}

open IU1634.Syntax
set_option maxHeartbeats 240000000
set_option maxRecDepth 42000

def code : Code (fun V _ => Cycles V) := by
  unfold Cycles Signature Diagram ArrowTable Tables BorelOp AddAt Commutes Inputs Discrete.Total
    Discrete.Listed Bundle Placed AbelianOn StandardAbelian Conjugation.GroupOn
    Language.Table Standard Discrete.Unary Discrete.PairOp Bits Discrete.Test Discrete.Sigma id
    Sets.productAt Sets.Product Sets.AtMost Sets.InjOn Sets.Map Sets.atPair Sets.ordered
    Sets.singleton
  quote1634

def Combined (M : Sets.{0}) := Closure.Combined M ∧ Cycles M
def sentence : Code (fun M _ => Combined M) := Closure.sentence.both code

theorem realized (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Combined M.toSets := by
  obtain ⟨M,n,a⟩ := Closure.realized w
  have h := Charts.core a.1.1.1.1.1.1
  obtain ⟨_,_,c,_⟩ := h.1
  exact ⟨M,n,a,cycles c h.2.2.2⟩

theorem con_additive_cycles (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence sentence.test) := by
  obtain ⟨M,_,a⟩ := realized (named_stages h)
  exact (Syntax.con_sentence sentence).mpr ⟨M,a⟩

end Operation
end Interval
end IU1636.Relative
