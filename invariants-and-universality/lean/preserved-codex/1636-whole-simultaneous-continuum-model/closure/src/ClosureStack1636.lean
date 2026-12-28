import ClosureSlots1636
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
namespace Closure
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
open Heisenberg (Twist null col both row)
open Summands (compose)
variable {X' Y' A' B' : GroupCode V} {R : Presentation V D.carrier}
variable {P₄ : Presentation V X'.carrier} {P₅ : Presentation V Y'.carrier}
variable {T : Twist (null G H)} {P₆ : Presentation V T.H.carrier}
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
variable {C : Cube G V.omega} {i' j' : V.N}

def Joint (u : V.N → Arrow H G) :=
  ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {i : 𝒳 → V.N} {x : 𝒳 → Point H},
    DN 𝒞 i → DG 𝒞 x → DG 𝒞 (fun t => (u (i t)).val (x t))

variable {u : V.N → Arrow H G} (C : Cube G V.omega)

theorem stack_at (d : Joint u) (x : Point H) (i : V.N) :
    atN C (assemble C (fun j => (u j).val x)) i = (u i).val x :=
  at_assemble C (φ:=fun j => (u j).val x) (fun j => d j (DG.const _ x)) i

theorem times (i : V.N) (x y : Point C.H) : atN C (x*y) i = atN C x i * atN C y i :=
  C.times i.nat x y

def stack (d : Joint u) : Arrow H C.H where
  val x := assemble C (fun i => (u i).val x)
  df := by
    intro _ _ x h
    exact assembleD C (φ:=fun t i => (u i).val (x t)) (fun t {_ _ _} i => d i (DG.const _ (x t)))
      (fun i => d i h.up.up)
  times := by
    intro x y
    apply ext (C:=C)
    intro i
    rw [times,stack_at _ d,stack_at _ d,stack_at _ d,Arrow.times]

theorem access (d : Joint u) (x : Point H) (i : V.N) :
    atN C ((stack C d).val x) i = (u i).val x := stack_at C d x i

def coord (i : V.N) : Arrow C.H G :=
  ⟨fun x => atN C x i,fun x => C.df x (DF.const _ i.val),times C i⟩

theorem coord_plot (i : V.N) : Regular (chart C P₁) P₁ (coord C i).val :=
  fun a h => entry a h i

theorem supplies (P : Presentation V G.carrier) : Supplies (chart C P) P := by
  have d : Joint (fun _ => idMap G) := fun _ h => h
  exact ⟨coord C 0,stack C d,coord_plot C _,fun x => access C (u:=fun _ => idMap G) d x 0⟩

end Closure
end Interval
end IU1636.Relative
