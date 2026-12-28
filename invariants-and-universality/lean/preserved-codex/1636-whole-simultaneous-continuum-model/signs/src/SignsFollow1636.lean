import SignsTransport1636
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

variable (C : Cube G V.omega) (L : Cube H V.omega) (p : Arrow G H) (n : V.N)
def Follows (x : Point C.H) (y : Point L.H) :=
  ∀ i, i < n → atN L y i = p.val (atN C x i)

theorem followsD : Formula (Follows C L p n) := by
  intro _ _ _ _ a b
  apply DP.allN
  apply DP.imp (DP.ltN (DN.read (DF.here _)) (DN.const _ _))
  exact IU16410.DP.eqG (L.df b.up (DN.read (DF.here _)))
    (p.df (C.df a.up (DN.read (DF.here _))))

theorem follow {P : Cube E V.omega} (W : Operator C B) (S : Operator L P) (q : Arrow D E)
    {φ : Point C.H → Point D} {ψ : Point L.H → Point E} (d : Internal φ) (f : Internal ψ)
    (e : ∀ x y, Follows C L p n x y → q.val (φ x) = ψ y) :
    ∀ x y, Follows C L p n x y → q.val (W.alt φ n x) = S.alt ψ n y := by
  apply transport W S q d f (followsD C L p n) _ e
  intro x y b i j h t k u
  rw [read_swap,read_swap]
  apply b
  unfold turn
  split
  · exact t
  split
  · exact h.trans t
  exact u

theorem composeD {φ : Point C.H → Point D} (d : Internal φ) (q : Arrow D E) :
    Internal (fun x => q.val (φ x)) := fun a => q.df (d a)

theorem commute {P : Cube E V.omega} (W : Operator C B) (S : Operator C P) (q : Arrow D E)
    {φ : Point C.H → Point D} (d : Internal φ) (x : Point C.H) :
    q.val (W.alt φ n x) = S.alt (fun y => q.val (φ y)) n x :=
  transport W S q d (composeD C d q) (R:=fun x y => x=y)
    (fun a b => IU16410.DP.eqG a b)
    (by rintro _ _ rfl _ _ _ _;rfl) (by rintro _ _ rfl;rfl) x x rfl

end Signs
end Interval
end IU1636.Relative
