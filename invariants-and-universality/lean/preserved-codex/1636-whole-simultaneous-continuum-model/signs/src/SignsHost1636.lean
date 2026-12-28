import SignsFollow1636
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
namespace Signs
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

open Values (Engine Output)
variable {O : Output V} (J : Engine O) (A : Cube J.C.H V.omega)
  {R₀ : Cube O.group V.omega} (W : Operator A R₀)

def host (n : V.N) := W.alt (J.base A n) n.next

theorem host_law (n : V.N) :
    Internal (host J A W n) ∧ Regular (chart A J.space) O.P (host J A W n) ∧
    Linear A n (host J A W n) ∧ Alternating A n.next (host J A W n) :=
  W.correct (J.baseD A n) O.comm (J.linear A n) O.law (J.regular A n)

theorem receives (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (S : Operator C B) (a : Abelian G) (u : V.AtMost G.carrier (V.power V.omega))
    (q : Arrow D O.group) {φ : Point C.H → Point D} (d : Internal φ) (l : Linear C n φ) :
    ∃ p : Arrow G J.C.H, Function.Injective p.val ∧
      ∀ x y, Follows C A p n.next x y → host J A W n y = q.val (S.alt φ n.next x) := by
  have k : Linear C n (fun x => q.val (φ x)) := by
    refine ⟨fun x y h => congrArg _ (l.1 x y h),?_⟩
    intro i x y z b t
    dsimp only
    rw [l.2 _ _ _ _ b t,q.times]
  obtain ⟨p,i,e⟩ := Values.shared J A C n c a u (composeD C d q) k
  refine ⟨p,i,?_⟩
  intro x y m
  exact (follow C A p n.next S W q d (J.baseD A n)
    (fun x y h => (e x y (fun j t => h j (N.lt_next_iff.mpr t))).symm) x y m).symm

end Signs
end Interval
end IU1636.Relative
