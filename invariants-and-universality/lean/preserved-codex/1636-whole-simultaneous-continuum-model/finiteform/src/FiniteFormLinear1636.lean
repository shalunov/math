import FiniteFormLaws1636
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

def Triple (n i : V.N) (x y z : Point C.H) :=
  atN C z i = atN C x i * atN C y i ∧
  ∀ j, j ≤ n → j ≠ i → atN C x j = atN C y j ∧ atN C x j = atN C z j

theorem linear (n i : V.N) (x y z : Point C.H) (a : i ≤ n) (h : Triple C n i x y z) :
    run C w z n = run C w x n * run C w y n := by
  let P (m : V.N) := i ≤ m → m ≤ n → run C w z m = run C w x m * run C w y m
  have u : ∀ m, P m := by
    intro m
    refine N.ind (P:=P) ?_ ?_ ?_ m
    · unfold P
      have d := DN.read (DF.input V)
      exact (DP.leN (DN.const _ _) d).imp ((DP.leN d (DN.const _ _)).imp
        (IU16410.DP.eqG (runD C w (DG.const _ _) d)
          ((runD C w (DG.const _ _) d).mul (runD C w (DG.const _ _) d))))
    · intro r _
      have q := le_antisymm r i.nonneg
      simpa only [q,start] using h.1
    intro k ih r b
    rw [next,next,next]
    rcases lt_or_eq_of_le r with d|d
    · obtain ⟨f,g⟩ := h.2 _ b d.ne'
      rw [ih (N.lt_next_iff.mp d) (le_trans (le_of_lt k.lt_next) b),←g,←f,w.left]
    have t (j) (l : j ≤ k) := h.2 j (le_trans l (le_trans (le_of_lt k.lt_next) b))
      (ne_of_lt (lt_of_le_of_lt l (d ▸ k.lt_next : k < i)))
    rw [←congr C w (x:=x) (y:=z) k (fun j l => (t j l).2),
      ←congr C w (x:=x) (y:=y) k (fun j l => (t j l).1),←d,h.1,w.right]
  exact u n a le_rfl

end FiniteForm
end Interval
end IU1636.Relative
