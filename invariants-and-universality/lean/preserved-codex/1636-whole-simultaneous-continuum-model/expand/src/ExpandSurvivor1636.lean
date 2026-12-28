import ExpandMask1636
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

theorem survivor (r : Ranks G f) (d : Internal ψ)
    (h : ∀ x, Letters C I n x → ψ x = mask C f n k φ x)
    (l : Linear C n φ) (m : Alternating C n.next φ) (v : k ≤ n) (t : Letters C I n x)
    (B : Cube D V.omega) :
    Signs.insert C B ψ k x = mask C f n k.next φ x := by
  let z := Signs.terms C B ψ k x
  have u (i) (a : i < k) : atN B z i =
      if Tail C f n x k.next ∧ Peak C f x k i then (φ x)⁻¹ else 1 :=
    term_eval d h l m v t a B
  change ψ x * (Signs.accum B z k)⁻¹ = _
  rw [h x t]
  by_cases g : φ x = 1
  · have b (i) (a : i < k) : atN B z i = 1 := by simp [u i a,g]
    simp [mask,g,Signs.empty B b]
  by_cases y : Tail C f n x k.next
  · obtain ⟨j,a,b⟩ := highest r m g v
    have e (i) (s : i < k) (p : i ≠ j) : atN B z i = 1 := by
      rw [u i s,ite_eq_right (fun w => p (only_peak r s.le a w.2 b))]
    rcases a.eq_or_lt with o|o
    · subst j
      have w (i) (s : i < k) := e i s s.ne
      simp [mask,advance v,y,b,Signs.empty B w]
    have q : ¬Peak C f x k k := fun w => o.ne (only_peak r a le_rfl b w)
    simp [mask,advance v,y,q,Signs.single B o e,u j o,b]
  have b (i) (a : i < k) : atN B z i = 1 := by simp [u i a,y]
  simp [mask,advance v,y,Signs.empty B b]

end Expand
end Interval
end IU1636.Relative
