import ClosureJoint1636
import ClosureBlocks1636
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

variable (C : Cube G V.omega) (s : Slots V) (t : Bilinear C.H C.H G)

def lane (i : V.N) := Truncation.pull t (slot C s i) (slot C s i)

theorem laneD (x y : Point C.H) : SequenceD (fun i => (lane C s t i).val x y) :=
  fun i => t.df (slots_joint C s i (DG.const _ _)) (slots_joint C s i (DG.const _ _))

def run (x y : Point C.H) := assemble C (fun i => (lane C s t i).val x y)

theorem output (x y : Point C.H) (i : V.N) :
    atN C (run C s t x y) i = (lane C s t i).val x y :=
  at_assemble C (laneD C s t x y) i

def parallel : Bilinear C.H C.H C.H where
  val := run C s t
  df := by
    intro _ _ x y h k
    exact assembleD C (φ:=fun z i => (lane C s t i).val (x z) (y z))
      (fun _ => laneD C s t _ _) (fun i => t.df (slots_joint C s i h.up.up)
        (slots_joint C s i k.up.up))
  left := by
    intro x y z
    apply ext (C:=C)
    intro i
    rw [times,output,output,output,Bilinear.left]
  right := by
    intro x y z
    apply ext (C:=C)
    intro i
    rw [times,output,output,output,Bilinear.right]

theorem measurable (h : t.Borel (chart C P₁) (chart C P₁) P₁) :
    (parallel C s t).Borel (chart C P₁) (chart C P₁) (chart C P₁) := by
  intro Z A x y a f g
  apply samples (C:=C) (fun k => ((parallel C s t).df (f.dg k) (g.dg k)).val)
  intro i
  simp only [parallel,output]
  exact h a (slot_plot C s i a f) (slot_plot C s i a g)

theorem represents (h : AdicForms.Represents t) : AdicForms.Represents (parallel C s t) := by
  intro X Y x y a b z
  obtain ⟨p,q,d,f,e⟩ := choose C t C.swap h x y a b z
  obtain ⟨u,i⟩ := gather C s p d
  obtain ⟨v,j⟩ := gather C s q f
  refine ⟨u,v,fun α β => ext (C:=C) (fun k => ?_)⟩
  simp only [parallel,output,lane,Truncation.pull,i,j,e]

end Closure
end Interval
end IU1636.Relative
