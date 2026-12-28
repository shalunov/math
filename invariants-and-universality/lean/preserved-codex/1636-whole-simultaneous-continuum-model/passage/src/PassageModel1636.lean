import PassageReceive1636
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

open Values (Output Engine Prescribed)

variable {O : Output V}

def Universal (J : Engine O) (A : Cube J.C.H V.omega) {P : Cube O.group V.omega}
    (W : Signs.Operator A P) (n : V.N) :=
  Internal (Signs.host J A W n) ∧ Regular (chart A J.space) O.P (Signs.host J A W n) ∧
  Linear A n (Signs.host J A W n) ∧ Alternating A n.next (Signs.host J A W n) ∧
  ∀ G : GroupCode V, ∀ C : Cube G V.omega, Abelian G → V.AtMost G.carrier (V.power V.omega) →
    (∀ φ : Point C.H → Point O.group, Internal φ → Linear C n φ → Alternating C n.next φ →
      ∃ p : Arrow G J.C.H, Function.Injective p.val ∧
      ∀ x y, Follows C A p n.next x y → Signs.host J A W n y = φ x) ∧
    (∀ D : GroupCode V, Abelian D → V.AtMost D.carrier (V.power V.omega) →
      ∀ φ : Point C.H → Point D, Internal φ → Linear C n φ → Alternating C n.next φ →
      ∃ (p : Arrow G J.C.H) (q : Arrow D O.group), Function.Injective p.val ∧
      Function.Injective q.val ∧
      ∀ x y, Follows C A p n.next x y → Signs.host J A W n y = q.val (φ x))

def Tensors (V : ZFCModel.{0}) :=
  ∃ (O : Output V) (J : Engine O) (A : Cube J.C.H V.omega)
    (P : Cube O.group V.omega) (W : Signs.Operator A P),
    Law J.space ∧ ∀ n, Prescribed J A n ∧ Universal J A W n

theorem tensors (c : V.Equinum (V.power V.omega) V.omegaTwo) (d : Displays V) : Tensors V := by
  obtain ⟨O,J,A,r,h⟩ := Values.prescribed c d
  obtain ⟨P⟩ := cube O.comm V.omega
  obtain ⟨W⟩ := Signs.operator A P
  refine ⟨O,J,A,P,W,r,fun n => ⟨h n,?_⟩⟩
  obtain ⟨i,l,u,v⟩ := Signs.host_law J A W n
  exact ⟨i,l,u,v,fun G C a k => ⟨fun _ => fixed J A W c a k,
    fun _ b e _ => arbitrary J A W c a k b e⟩⟩

theorem realized (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Operation.Combined M.toSets ∧ Tensors M := by
  obtain ⟨M,m,a⟩ := Operation.realized w
  have z := Charts.core a.1.1.1.1.1.1.1
  obtain ⟨_,_,c,_⟩ := z.1
  exact ⟨M,m,a,tensors c z.2.2.2⟩

theorem model (h : Syntax.Con Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Operation.Combined M.toSets ∧ Tensors M :=
  realized (named_stages h)

end Passage
end Interval
end IU1636.Relative
