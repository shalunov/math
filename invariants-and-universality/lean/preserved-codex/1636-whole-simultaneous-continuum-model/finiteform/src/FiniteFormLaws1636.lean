import FiniteFormOrbit1636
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
namespace FiniteForm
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

variable (C : Cube G V.omega) (w : Bilinear G G G)

theorem congr {x y : Point C.H} (n : V.N)
    (e : ∀ i, i ≤ n → atN C x i = atN C y i) : run C w x n = run C w y n := by
  have h : ∀ m, m ≤ n → run C w x m = run C w y m := by
    intro m
    refine N.ind (P:=fun m => m ≤ n → run C w x m = run C w y m) ?_ ?_ ?_ m
    · exact (DP.leN (DN.read (DF.input V)) (DN.const _ _)).imp (IU16410.DP.eqG
        (runD C w (DG.const _ _) (DN.read (DF.input V)))
        (runD C w (DG.const _ _) (DN.read (DF.input V))))
    · intro t
      rw [start,start,e _ t]
    intro k ih t
    rw [next,next,e _ t,ih (le_trans (le_of_lt k.lt_next) t)]
  exact h n le_rfl

theorem measurable {x : V.obj → Point C.H} (b : w.Borel P₁ P₁ P₁) (a : Family V Z A)
    (u : Sample (chart C P₁) Z A x) (n : V.N) :
    Sample P₁ Z A (fun z => run C w (x z) n) := by
  let E (m : V.N) := Signal V Z A P₁.K (fun t => P₁.put (run C w (x t) m).v)
  have h (m : V.N) (i : E m) : Sample P₁ Z A (fun z => run C w (x z) m) :=
    ⟨fun d => (runD C w (u.dg d) (DN.const _ _)).val,fun _ _ => Point.mem _,i⟩
  apply h
  refine N.ind (P:=E) ?_ ?_ ?_ n
  · unfold E Signal Event
    apply DP.every
    apply DP.imp (by cells1634)
    apply DP.some
    apply DP.both (by cells1634)
    apply DP.every
    apply DP.imp (by cells1634)
    exact (DP.mem (DF.here _) DF.here1).iff (DP.mem DF.here2
      (P₁.encode (runD C w (u.dg (DF.here _)) (DN.read (DF.input V).up.up.up)).val))
  · unfold E
    simp only [start]
    exact (entry a u 0).2.2
  intro k r
  unfold E
  simp only [next]
  exact (b a (h _ r) (entry a u k.next)).2.2

end FiniteForm
end Interval
end IU1636.Relative
