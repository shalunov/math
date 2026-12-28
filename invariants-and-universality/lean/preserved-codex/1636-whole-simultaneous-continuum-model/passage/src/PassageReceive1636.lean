import PassageAverage1636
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

open Values (Output Engine)
variable {O : Output V} (J : Engine O) (A : Cube J.C.H V.omega)
  {P : Cube O.group V.omega} (W : Signs.Operator A P)

theorem receive (c : V.Equinum (V.power V.omega) V.omegaTwo) (a : Abelian G)
    (u : V.AtMost G.carrier (V.power V.omega)) (q : Arrow D O.group)
    (d : Internal φ) (l : Linear C n φ) (t : Alternating C n.next φ) :
    ∃ p : Arrow G J.C.H, Function.Injective p.val ∧
      ∀ x y, Follows C A p n.next x y → Signs.host J A W n y = q.val (φ x) := by
  have k : Linear C n (fun x => q.val (φ x)) := by
    refine ⟨fun x y h => congrArg _ (l.1 x y h),?_⟩
    intro i x y z b s
    dsimp only
    rw [l.2 _ _ _ _ b s,q.times]
  have j : Alternating C n.next (fun x => q.val (φ x)) :=
    fun x i j v w e => (congrArg q.val (t x i j v w e)).trans q.one
  have h : V.AtMost G.carrier V.omegaTwo := by
    obtain ⟨f,g,i,_⟩ := c
    exact IU16410.ZFCModel.trans u ⟨f,g,i⟩
  obtain ⟨S⟩ := Signs.operator C P
  obtain ⟨ψ,e,b,f⟩ := lift S a O.comm O.roots.div h (Signs.composeD C d q) k j
  obtain ⟨p,i,r⟩ := Signs.receives J A W c S a u (Closure.idMap O.group) e b
  refine ⟨p,i,fun x y z => (r x y z).trans ?_⟩
  rw [f]
  rfl

theorem fixed (c : V.Equinum (V.power V.omega) V.omegaTwo) (a : Abelian G)
    (u : V.AtMost G.carrier (V.power V.omega)) {φ : Point C.H → Point O.group}
    (d : Internal φ) (l : Linear C n φ) (t : Alternating C n.next φ) :
    ∃ p : Arrow G J.C.H, Function.Injective p.val ∧
      ∀ x y, Follows C A p n.next x y → Signs.host J A W n y = φ x :=
  receive J A W c a u (Closure.idMap O.group) d l t

theorem arbitrary (c : V.Equinum (V.power V.omega) V.omegaTwo) (a : Abelian G)
    (u : V.AtMost G.carrier (V.power V.omega)) (b : Abelian D)
    (v : V.AtMost D.carrier (V.power V.omega))
    (d : Internal φ) (l : Linear C n φ) (t : Alternating C n.next φ) :
    ∃ (p : Arrow G J.C.H) (q : Arrow D O.group), Function.Injective p.val ∧
      Function.Injective q.val ∧
      ∀ x y, Follows C A p n.next x y → Signs.host J A W n y = q.val (φ x) := by
  obtain ⟨q,e⟩ := O.embeds D b v
  obtain ⟨p,i,m⟩ := receive J A W c a u q d l t
  exact ⟨p,q,i,e,m⟩

end Passage
end Interval
end IU1636.Relative
