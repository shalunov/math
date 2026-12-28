import SignsLaws1636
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

variable {P : Cube E V.omega}

theorem along (q : Arrow D E) {a : Point B.H} {b : Point P.H}
    (e : ∀ i, i < n → q.val (atN B a i) = atN P b i) :
    q.val (accum B a n) = accum P b n := by
  refine N.ind (P:=fun i => i ≤ n → q.val (accum B a i) = accum P b i) ?_ ?_ ?_ n le_rfl
  · exact (DP.leN (DN.read (DF.input V)) (DN.const _ _)).imp
      (IU16410.DP.eqG (q.df (accumD B (DG.const _ _) (DN.read (DF.input V))))
        (accumD P (DG.const _ _) (DN.read (DF.input V))))
  · intro _
    rw [initial,initial,q.one]
  intro k h l
  have u := N.next_le_iff.mp l
  rw [more,more,q.times,e _ u,h u.le]

theorem transport (W : Operator C B) (S : Operator L P) (q : Arrow D E)
    {φ : Point C.H → Point D} {ψ : Point L.H → Point E} (d : Internal φ) (f : Internal ψ)
    {R : Point C.H → Point L.H → Prop} (r : Formula R)
    (u : ∀ x y, R x y → ∀ i j, i < j → j < n → R (swap C x i j) (swap L y i j))
    (e : ∀ x y, R x y → q.val (φ x) = ψ y) :
    ∀ x y, R x y → q.val (W.alt φ n x) = S.alt ψ n y := by
  let F (k : V.N) := ∀ x y, R x y → q.val (W.alt φ k x) = S.alt ψ k y
  refine N.ind (P:=fun k => k ≤ n → F k) ?_ ?_ ?_ n le_rfl
  · unfold F Operator.alt
    apply DP.imp (DP.leN (DN.read (DF.input V)) (DN.const _ _))
    apply IU16410.DP.allG
    apply IU16410.DP.allG
    apply DP.imp (r (DG.read DF.here1) (DG.read (DF.here _)))
    exact IU16410.DP.eqG (q.df (W.df (DF.const _ _) (DN.read (DF.input V).up.up) (DG.read DF.here1)))
      (S.df (DF.const _ _) (DN.read (DF.input V).up.up) (DG.read (DF.here _)))
  · intro _
    unfold F
    rw [W.start d,S.start f]
    exact e
  intro k ih l x y h
  have v := N.next_le_iff.mp l
  have g := ih v.le
  rw [W.step d,S.step f,insert,insert,q.times,q.inverse,g _ _ h]
  congr 2
  apply along
  intro i a
  unfold Operator.alt
  rw [at_term _ _ _ (W.internal (save φ) k),at_term _ _ _ (S.internal (save ψ) k)]
  exact g _ _ (u x y h i k a v)

end Signs
end Interval
end IU1636.Relative
