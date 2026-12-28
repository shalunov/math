import PassageSequence1636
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

variable (W : Signs.Operator C B) {P : Cube B.H V.omega} (S : Signs.Operator C P)
variable {q : Arrow B.H D}

theorem average (e : ∀ x y, IntegralForms.Stable B x y → q.val x = y)
    (t : Cyclic.Sequence G U J)
    (l : ∀ i : V.N, Local W n (V.ev U i.val) φ (act C.H D (V.ev f i.val))) :
    Linear C n (fun x => q.val (seq C B f x)) := by
  constructor
  · intro x y h
    apply congrArg q.val
    apply Signs.ext B
    intro i
    rw [at_seq,at_seq]
    exact (l i).1 _ _ h
  intro i x y z b a
  dsimp only
  rw [←q.times]
  apply IntegralForms.equal B q e
  apply Late.mono ((eventual t n x).both ((eventual t n y).both (eventual t n z)))
  intro j g
  rw [B.times j.nat]
  change atN B (seq _ _ _ _) j = atN B (seq _ _ _ _) j * atN B (seq _ _ _ _) j
  rw [at_seq,at_seq,at_seq]
  exact (l j).2.2 i b x y z g.1 g.2.1 g.2.2 a

theorem recovers (S : Signs.Operator C P) (e : ∀ x y, IntegralForms.Stable B x y → q.val x = y)
    (t : Cyclic.Sequence G U J)
    (l : ∀ i : V.N, Local W n (V.ev U i.val) φ (act C.H D (V.ev f i.val))) :
    W.alt (fun x => q.val (seq C B f x)) n.next = φ := by
  funext x
  rw [←Signs.commute C n.next S W q (seqD C B f)]
  apply e
  apply Late.mono (eventual t n x)
  intro i h
  change atN B _ i = _
  rw [at_alt C B f W S]
  exact (l i).2.1 _ h

theorem lift (g : Abelian G) (b : Abelian D) (v : Divisible D) (u : V.AtMost G.carrier V.omegaTwo)
    (d : Internal φ) (h : Linear C n φ) (m : Alternating C n.next φ) :
    ∃ ψ : Point C.H → Point D, Internal ψ ∧ Linear C n ψ ∧ W.alt ψ n.next = φ := by
  obtain ⟨U,J,t⟩ := Cyclic.cyclic_exhaustion g
  obtain ⟨f,l⟩ := family W g b u d h m t
  obtain ⟨q,e⟩ := IntegralForms.average B b v
  obtain ⟨P⟩ := cube B.swap V.omega
  obtain ⟨S⟩ := Signs.operator C P
  exact ⟨fun x => q.val (seq C B f x),fun a => q.df (seqD C B f a),
    average W e t l,recovers W S e t l⟩

end Passage
end Interval
end IU1636.Relative
