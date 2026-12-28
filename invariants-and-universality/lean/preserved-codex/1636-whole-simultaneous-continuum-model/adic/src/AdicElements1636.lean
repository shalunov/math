import AdicCompletion1636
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
namespace Adic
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}
open Heisenberg (BorelSet)
variable {r : Restriction (Threads F C) H}

namespace Completion
variable (L : Completion F P₁)

def val (x : Point L.H) (i : V.N) := atN L.C (L.r.val (L.q.sectionAt x)) i

theorem df {x : 𝒳 → Point L.H} {i : 𝒳 → V.N} (a : DG 𝒞 x) (b : DN 𝒞 i) :
    DG 𝒞 (fun t => L.val (x t) (i t)) := L.C.df (L.r.df (L.q.lift_df a)) b

theorem coherent (x : Point L.H) : Coherent F (L.val x) := L.r.mem _

theorem plot {x : V.obj → Point L.H} (a : Family V Z A) (h : Sample L.Q Z A x) (i) :
    Sample P₁ Z A (fun t => L.val (x t) i) :=
  entry a (L.induced.mp (L.read a h)) i

theorem ext {x y : Point L.H} (a : ∀ i, Cong (F.val i) (L.val x i) (L.val y i)) : x = y :=
  (L.q.back x).symm.trans (((same L.r L.q _ _).mpr a).trans (L.q.back y))

theorem swap (x y : Point L.H) : x*y = y*x := by
  obtain ⟨x,rfl⟩ := L.q.onto x
  obtain ⟨y,rfl⟩ := L.q.onto y
  rw [←L.q.times,←L.q.times,abelian L.r]

theorem times (x y : Point L.H) (i : V.N) :
    Cong (F.val i) (L.val (x*y) i) (L.val x i * L.val y i) := by
  have h := (same L.r L.q (L.q.sectionAt (x*y)) (L.q.sectionAt x * L.q.sectionAt y)).mp
    (by rw [L.q.times,L.q.back,L.q.back,L.q.back]) i
  rw [L.r.times,atN,atN,L.C.times i.nat] at h
  exact h

theorem pow (x : Point L.H) (n i : V.N) :
    Cong (F.val i) (L.val (power x n) i) (power (L.val x i) n) := by
  have h := (same L.r L.q (L.q.sectionAt (power x n)) (power (L.q.sectionAt x) n)).mp
    (by rw [L.q.toArrow.pow,L.q.back,L.q.back]) i
  rw [L.r.toArrow.pow,atN,atN,L.C.repeat_at i.nat] at h
  exact h

theorem one (i : V.N) : Cong (F.val i) (L.val 1 i) 1 := by
  simpa only [start] using L.pow 1 0 i
end Completion

end Adic
end Interval
end IU1636.Relative
