import PassageFamily1636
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
namespace Passage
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
open Signs (turn swap read_swap Alternating)
open Heisenberg (before)
variable {f : V.obj} {W : Signs.Operator C B}
open Signs (Follows)
open Cosets (Restriction)
open Expand (Letters lettersD)
open Stitch (Late)
variable {ρ₀ : Point G → Prop} {p : Restriction ρ₀ H}

variable (C : Cube G V.omega) (B : Cube D V.omega) (f : V.obj)

def seq (x : Point C.H) := assemble B (fun i => act C.H D (V.ev f i.val) x)

theorem seq_internal (x : Point C.H) : SequenceD (fun i => act C.H D (V.ev f i.val) x) :=
  fun i => actD ((DF.const _ _).ev i) (DG.const _ _)

theorem seqD : Internal (seq C B f) := fun {_ _ x} a =>
  assembleD B (φ:=fun t i => act C.H D (V.ev f i.val) (x t))
    (fun _ => seq_internal C f _) (fun i => actD ((DF.const _ _).ev i) a.up.up)

theorem at_seq (x : Point C.H) (i : V.N) :
    atN B (seq C B f x) i = act C.H D (V.ev f i.val) x := at_assemble B (seq_internal C f x) i

def coordinate (i : V.N) : Arrow B.H D where
  val x := atN B x i
  df x := B.df x (DF.const _ _)
  times := B.times i.nat

variable {P : Cube B.H V.omega} (W : Signs.Operator C B) (S : Signs.Operator C P)

theorem at_alt (x : Point C.H) (i n : V.N) :
    atN B (S.alt (seq C B f) n x) i = W.alt (act C.H D (V.ev f i.val)) n x := by
  have t := Signs.commute C n S W (coordinate B i) (seqD C B f) x
  have l : (fun y => (coordinate B i).val (seq C B f y)) = act C.H D (V.ev f i.val) :=
    funext fun y => at_seq C B f y i
  rw [l] at t
  exact t

end Passage
end Interval
end IU1636.Relative
