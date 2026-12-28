import ExpandLift1636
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

variable (C : Cube G V.omega) (L : Cube H V.omega) (α : Point G → Point H)

def along (x : Point C.H) := assemble L (fun i => α (atN C x i))

theorem track (d : Internal α) (x : Point C.H) : SequenceD (fun i => α (atN C x i)) :=
  fun i => d (C.df (DG.const _ _) i)

theorem alongD (d : Internal α) : Internal (along C L α) :=
  fun {_ _ x} a =>
    assembleD L (φ:=fun z i => α (atN C (x z) i)) (fun _ => track C _ d _)
      (fun i => d (C.df a.up.up i))

theorem along_at (d : Internal α) (x : Point C.H) (i : V.N) :
    atN L (along C L α x) i = α (atN C x i) :=
  at_assemble L (track C _ d x) i

variable (q : Arrow H G) (p : Restriction ρ₀ H)

theorem pull {φ : Point C.H → Point D} (u : Linear C n φ) :
    Linear L n (fun x => φ (along L C q.val x)) := by
  constructor
  · intro x y h
    apply u.1
    intro i v
    rw [along_at _ _ _ q.df,along_at _ _ _ q.df,h _ v]
  intro i x y z h t
  apply u.2 _ _ _ _ h
  constructor
  · rw [along_at _ _ _ q.df,along_at _ _ _ q.df,along_at _ _ _ q.df,t.1,q.times]
  intro j a e
  obtain ⟨b,c⟩ := t.2 j a e
  simp only [along_at _ _ _ q.df,←b,←c,and_self]

theorem pull_alt {φ : Point C.H → Point D} (u : Alternating C n φ) :
    Alternating L n (fun x => φ (along L C q.val x)) := by
  intro x i j s t h
  apply u _ _ _ s t
  rw [along_at _ _ _ q.df,along_at _ _ _ q.df,h]

def cut (H : GroupCode V) (x : Point G) := Point.read H x.v

theorem cutD (H : GroupCode V) : Internal (cut (G:=G) H) :=
  fun u => DG.read u.val

theorem retract {x : Point L.H} {y : Point C.H} (h : Follows L C p.toArrow n x y)
    (u : i < n) : atN L (along C L (cut H) y) i = atN L x i := by
  rw [along_at _ _ _ (cutD H),h _ u,cut,p.inc,Point.read_v]

end Passage
end Interval
end IU1636.Relative
