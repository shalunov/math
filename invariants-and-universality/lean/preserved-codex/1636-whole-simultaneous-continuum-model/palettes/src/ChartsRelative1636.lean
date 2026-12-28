import ChartsTables1636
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
namespace Charts
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}

open IU1634.Syntax
set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

def palettesCode : Code (fun V _ => Palettes V) := by
  unfold Palettes Table Standard Bits Discrete.Test Discrete.Sigma id
    Sets.productAt Sets.Product Sets.AtMost Sets.InjOn Sets.Map Sets.atPair Sets.ordered Sets.singleton
  quote1634

def Combined (M : Sets.{0}) := Profiles.Combined M ∧ Palettes M

def sentence : Code (fun M _ => Combined M) :=
  Profiles.sentence.both palettesCode

theorem core (a : Profiles.Combined V.toSets) : Core V.toSets :=
  a.1.1.1.1.1.1.1.1

theorem realized (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Combined M.toSets := by
  obtain ⟨M,n,a⟩ := Profiles.realized w
  exact ⟨M,n,a,palettes (core a).2.2.2⟩

theorem con_palettes (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence sentence.test) := by
  obtain ⟨M,_,a⟩ := realized (named_stages h)
  exact (Syntax.con_sentence sentence).mpr ⟨M,a⟩
end Charts
end Interval
end IU1636.Relative
