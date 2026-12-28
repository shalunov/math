import ValuesOutput1636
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
namespace Values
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
open BorelFunctions (Roots)
open Heisenberg (Twist null row col both projections row_eq col_eq)
open Closure (Receives Supplies)
variable {L : Rational.Line V} {E : Circle V}
variable {S : Sparse.Sum L.H (V.power V.omega)} {B : Sparse.Sum E.G (V.power V.omega)}
variable {D : GroupCode V} {R : Presentation V D.carrier}

open Closure (slots split supplies parallel represents measurable)

structure Engine (O : Output V) where
  U : Closure.Self V
  C : Cube U.H V.omega
  out : Arrow U.H O.group
  lift : Arrow O.group U.H
  borel : Regular U.P O.P out.val
  back : ∀ x, out.val (lift.val x) = x

theorem engine (O : Output V) (d : Displays V) : Nonempty (Engine O) := by
  obtain ⟨L,j⟩ := Closure.renders d O.comm O.law O.roots
  obtain ⟨C⟩ := cube L.comm V.omega
  obtain ⟨s⟩ := Closure.slots V
  obtain ⟨a⟩ := Closure.split C s L.P
  have i := supplies C L.P
  obtain ⟨w,b,h⟩ := L.expands C.H _ a i
  obtain ⟨f,g,k,v⟩ := i.trans j
  have e : Receives C.H := by
    intro X x y
    obtain ⟨p,l⟩ := O.embeds X x y
    exact ⟨compose p g,(Function.LeftInverse.injective (f:=g.val) (g:=f.val) v).comp l⟩
  obtain ⟨p,l,r⟩ := Closure.injective a e (R:=chart C L.P)
    ⟨parallel C s w,Closure.measurable C s w b,Closure.represents C s w h⟩
  obtain ⟨D⟩ := cube C.swap V.omega
  exact ⟨⟨⟨C.H,_,C.swap,Palette.array_law C (V.refl_bound _) L.law,e,p,l,r⟩,D,f,g,k,v⟩⟩

end Values
end Interval
end IU1636.Relative
