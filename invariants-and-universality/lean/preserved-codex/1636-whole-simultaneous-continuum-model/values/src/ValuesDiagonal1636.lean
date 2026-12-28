import ValuesProjection1636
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
open FiniteForm (Axis Form Word Aligned Input Labels Triple run feed)
variable {O : Output V} {J : Engine O} {A₀ : Cube J.C.H V.omega}

def Linear (C : Cube G V.omega) (n : V.N) (φ : Point C.H → Point D) :=
  (∀ x y, (∀ i, i ≤ n → atN C x i = atN C y i) → φ x = φ y) ∧
  ∀ i x y z, i ≤ n → Triple C n i x y z → φ z = φ x * φ y

namespace Engine
variable (J : Engine O) (B : Cube J.C.H V.omega)

def diag (x : Point B.H) := assemble J.C (fun i => atN J.C (atN B x i) i)

theorem diagD : Internal (J.diag B) :=
  fun {_ _ x} a =>
  assembleD J.C (φ:=fun z i => atN J.C (atN B (x z) i) i)
    (fun _ {_ _ _} i => J.C.df (B.df (DG.const _ _) i) i)
    (fun i => J.C.df (B.df a.up.up i) i)

theorem read_diag (x : Point B.H) (i : V.N) :
    atN J.C (J.diag B x) i = atN J.C (atN B x i) i :=
  at_assemble J.C (φ:=fun k => atN J.C (atN B x k) k)
    (fun k => J.C.df (B.df (DG.const _ _) k) k) i

abbrev space := chart J.C J.U.P

theorem diagonal : Regular (chart B J.space) J.space (J.diag B) := by
  intro Z A x a u
  apply samples (fun d => (J.diagD B (u.dg d)).val)
  intro n
  simp only [J.read_diag]
  exact entry a (entry a u n) n

def base (n : V.N) (x : Point B.H) := J.out.val (run J.C J.U.t (J.diag B x) n)

theorem baseD (n : V.N) : Internal (J.base B n) :=
  fun a => J.out.df (FiniteForm.runD J.C J.U.t (J.diagD B a) (DN.const _ _))

theorem regular (n : V.N) : Regular (chart B J.space) O.P (J.base B n) :=
  fun a u => J.borel a (FiniteForm.measurable J.C J.U.t J.U.borel a (J.diagonal B a u) n)

theorem linear (n : V.N) : Linear B n (J.base B n) := by
  constructor
  · intro x y e
    apply congrArg J.out.val
    apply FiniteForm.congr
    intro i h
    rw [read_diag,read_diag,e i h]
  intro i x y z t h
  unfold base
  rw [←J.out.times]
  apply congrArg J.out.val
  apply FiniteForm.linear _ _ n i _ _ _ t
  constructor
  · rw [read_diag,read_diag,read_diag,h.1]
    exact J.C.times i.nat _ _
  intro k a b
  obtain ⟨p,q⟩ := h.2 k a b
  rw [read_diag,read_diag,read_diag,p,←q,←p]
  exact ⟨rfl,rfl⟩

end Engine
end Values
end Interval
end IU1636.Relative
