import CanonicalQuotient1636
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
namespace Canonical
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
open Values (Output Engine)
open Heisenberg (Kills)
open Discrete (StandardAbelian AbelianOn)
variable {L : Rational.Line V} {E : Circle V} {O : Output V}
variable {D : GroupCode V} {R : Presentation V D.carrier}
variable {Y₀ L₀ K₀ N O₀ Λ J₀ g h v b c : V.obj}
open Discrete (Total Bundle Placed Accepts)
open Operation (AddAt)
open Summands (Into)
open Values (Linear)
open Signs (Alternating)
variable {S₁ T₁ N₁ W₁ F₁ B₁ J₁ Θ Z₀ X₀ X₁ Y₁ F₀ : V.obj}
variable {r₁ : Realization (G:=G) P₁} {r₂ : Realization (G:=D) R}
variable {φ : Point C.H → Point D}
open FiniteForm (Axis Word Form Aligned)
variable {J₂ : Engine O} {A₂ : Cube J₂.C.H V.omega}
variable {r₀ : Realization (G:=O.group) O.P} {r₃ : Realization (G:=J₂.C.H) J₂.space}

open IU16410 (CountableModel)

/-- Retain the order and the actual generic. The last conjunct is evaluated
on the quotient by that generic, with the same witnesses for both powers
and the same original ladder set transported from the ground. -/
def FinalStage (V : ZFCModel.{0}) (T D : V.obj) :=
  ∃ s : Glass.System V, ∃ G, ∃ g : Generic s.order G,
    let o := Glass.System.blank V
    World s.code g o ∧ Preserves s.code g o ∧ ∃ z,
      let E := model s.code g o z
      CountableModel E ∧ ScaleAt E (inc g o T) ∧ Adec E ∧ Displays E ∧
        Guesses E (inc g o D) ∧ ClubGuess E (inc g o D) ∧ Combined E.toSets

variable {v : Scale V} {Δ : Orders v}

def BeforeFinal (a : Δ.Choices) (S : V.obj) :=
  let M := stage a
  let T := inc a.minimal.right (base V) v.c
  let D := inc a.minimal.right (base V) S
  World Δ.ground_codes.locks a.minimal.right (base V) ∧
  CountableModel M ∧ Prepared M T ∧ Guesses M D ∧ ClubGuess M D ∧
  ∃ b : Canvas.System M, b.T = T ∧ ∃ G, ∃ g : Generic b.full G,
    let o := Canvas.System.blank M
    let c := b.coded M.omegaTwo
    World c g o ∧ Preserves c g o ∧ ∃ z,
      let E := model c g o z
      Base E (inc g o b.T) ∧ Guesses E (inc g o D) ∧ ClubGuess E (inc g o D) ∧
        FinalStage E (inc g o b.T) (inc g o D)

def FullStages :=
  ∃ M : ZFCModel.{0}, CountableModel M ∧ M.GCH ∧
    ∃ v : Scale M, ∃ d : Orders v, ∃ a : d.Choices, ∃ S, M.AtMost S M.omegaTwo ∧
      (∀ l, M.mem l S ↔ Ladder M l) ∧ BeforeFinal a S

theorem full_stages (h : Syntax.Con Syntax.ordinary) : FullStages := by
  obtain ⟨M,n,j,v,d,a,S,u,l,w,m,y,k,t,b,e,G,g,U,p,z,r,f,q,s,H,h',o,P,Z,N,T,A,D,B,L⟩ :=
    named_stages h
  exact ⟨M,n,j,v,d,a,S,u,l,w,m,y,k,t,b,e,G,g,U,p,z,r,f,q,s,H,h',o,P,Z,N,T,A,D,B,L,
    on_model T A D B L⟩

theorem realized (w : FullStages) :
    ∃ M : ZFCModel.{0}, CountableModel M ∧ Combined M.toSets := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s,_,g,_,_,z,n,_,_,_,_,_,h⟩ := w
  exact ⟨model s.code g _ z,n,h⟩

end Canonical
end Interval
end IU1636.Relative
