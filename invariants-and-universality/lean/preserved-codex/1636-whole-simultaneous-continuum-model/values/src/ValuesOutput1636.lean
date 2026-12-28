import ValuesProduct1636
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

/-- Splitting each finite-support pair into its two components realizes
the rational and circle summands with the same Cantor index. -/
structure Output (V : ZFCModel.{0}) where
  Q : Rational.Line V
  A : Circle V
  F : Sparse.Sum Q.H (V.power V.omega)
  J : Sparse.Sum A.G (V.power V.omega)
  W : Twist (null F.H J.H)
  P : Presentation V W.H.carrier
  law : Law P
  roots : Roots P

namespace Output
variable (O : Output V)
abbrev group := O.W.H

theorem comm : Abelian O.group := Heisenberg.swap O.W O.F.abelian O.J.abelian
theorem embeds : Receives O.group := accepts O.W

end Output

theorem setup (g : Abelian G) (b : V.AtMost G.carrier V.omega) (v : Divisible G) :
    ∃ (B : Sparse.Sum G (V.power V.omega)) (P : Presentation V B.H.carrier), Law P ∧ Roots P := by
  obtain ⟨Q⟩ := Palette.present b G.unit_mem
  have l := Palette.law b Q
  obtain ⟨B,P,_,s,k,_⟩ := standard_sum (cantor V) g l
  exact ⟨B,P,k,Character.roots (B':=B) s g l (BorelFunctions.countable b v Q)⟩

theorem output (V : ZFCModel.{0}) : Nonempty (Output V) := by
  obtain ⟨Q⟩ := Rational.line V
  obtain ⟨A⟩ := circle V
  obtain ⟨F,P,p,i⟩ := setup Q.swap Q.count Q.div
  obtain ⟨J,S,s,k⟩ := setup A.swap A.count A.divisible
  obtain ⟨W⟩ := Heisenberg.twist (null F.H J.H) J.abelian
  obtain ⟨R,r⟩ := Normalized.product W p s
  exact ⟨⟨Q,A,F,J,W,R,r.law,product_roots r i k⟩⟩

end Values
end Interval
end IU1636.Relative
