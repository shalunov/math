import ExpandRow1636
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
namespace Expand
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
open FiniteForm (Triple)
open Values (Linear)
variable {D E : GroupCode V} {B : Cube D V.omega} {L : Cube H V.omega}
variable {R : Presentation V D.carrier}
variable {i j k n m r s : V.N}
variable {x y z : Point C.H}
variable {f g : V.N → Point D}
open Cyclic (Basis whole hull_le)
open Summands (Compatible)
open Signs (put read_put kept putD act actD active codes save saved recover)
variable {φ ψ τ : Point C.H → Point D}
variable {Q : Cube D C.H.carrier}

namespace Rows
variable (F : Rows C I k φ)
def val (x : Point C.H) := (F.map x).val (atN C x k)

theorem internal : Internal F.val := fun x => F.df x (C.df x (DN.const _ _))

theorem agree (b : Basis (whole G) I) (h : Prefix C n φ)
    (e : ∀ i, i ≤ n → i ≠ k → atN C x i = atN C y i) (u : Point G) :
    (F.map x).val u = (F.map y).val u := by
  apply Heisenberg.same b
  intro t l
  rw [F.letter x t l,F.letter y t l]
  apply h
  intro i a
  rw [read_put,read_put]
  by_cases g : i=k
  · rw [ite_eq_left g,ite_eq_left g]
  rw [e _ a g]

theorem initial (b : Basis (whole G) I) (h : Prefix C n φ) (v : k ≤ n) :
    Prefix C n F.val := by
  intro x y e
  rw [val,val,e _ v,F.agree b h (x:=x) (y:=y) (fun i u _ => e i u)]

theorem slot (b : Basis (whole G) I) (h : Prefix C n φ) : Slot C n k F.val := by
  intro x y z r
  have i := F.agree b h (x:=x) (y:=y) (fun i u e => (r.2 i u e).1)
  have j := F.agree b h (x:=x) (y:=z) (fun i u e => (r.2 i u e).2)
  rw [val,val,val,r.1,←j,←i,Arrow.times]

theorem agrees (l : Letters C I n x) (v : k ≤ n) : F.val x = φ x := by
  rw [val,F.letter _ _ (l _ v),kept]

end Rows

end Expand
end Interval
end IU1636.Relative
