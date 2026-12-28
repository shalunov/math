import ExpandSurvivor1636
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
open Signs (turn swap read_swap Alternating)
open Heisenberg (before)
variable {f : V.obj} {W : Signs.Operator C B}

variable (W : Signs.Operator C B)

theorem prefix_lemma (r : Ranks G f) (l : Linear C n φ) (m : Alternating C n.next φ)
    (d : Internal φ) (e : Internal ψ)
    (u : ∀ x, Letters C I n x → ψ x = mask C f n 0 φ x) :
    ∀ x, Letters C I n x → W.alt ψ n.next x = φ x := by
  let P (k : V.N) := ∀ x, Letters C I n x → W.alt ψ k x = mask C f n k φ x
  have g : P n.next := by
    refine N.ind (P:=fun k => k ≤ n.next → P k) ?_ ?_ ?_ n.next le_rfl
    · apply DP.imp (DP.leN (DN.read (DF.input V)) (DN.const _ _))
      apply IU16410.DP.allG
      apply DP.imp (lettersD (DG.read (DF.here _)))
      exact IU16410.DP.eqG
        (W.df (DF.const _ _) (DN.read (DF.input V).up) (DG.read (DF.here _)))
        (maskD d (DN.read (DF.input V).up) (DG.read (DF.here _)))
    · intro _
      unfold P
      rw [W.start e]
      exact u
    intro k h v x t
    rw [W.step e]
    exact survivor r (W.internal _ _) (h (k.lt_next.le.trans v)) l m
      (N.lt_next_iff.mp (N.next_le_iff.mp v)) t B
  intro x t
  have q : Tail C f n x n.next :=
    fun _ a b => (not_lt_of_ge (a.trans b) n.lt_next).elim
  rw [g _ t,mask,ite_eq_left q]

theorem lift (a : Abelian G) (b : Abelian D) (u : V.AtMost G.carrier V.omegaTwo)
    (s : Basis (whole G) I) (d : Internal φ) (l : Linear C n φ) (m : Alternating C n.next φ) :
    ∃ ψ : Point C.H → Point D, Internal ψ ∧ Linear C n ψ ∧ W.alt ψ n.next = φ := by
  obtain ⟨f,r⟩ := ranks u
  obtain ⟨ψ,e,k,h⟩ := initial a b s f d l
  exact ⟨ψ,e,k,unique s (W.internal _ _) d (W.laws e b k le_rfl).1 l
    (prefix_lemma W r l m d e h)⟩

end Expand
end Interval
end IU1636.Relative
