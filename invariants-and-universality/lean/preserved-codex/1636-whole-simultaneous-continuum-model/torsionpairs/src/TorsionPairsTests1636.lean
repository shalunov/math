import TorsionPairsSum1636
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
namespace TorsionPairs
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open Heisenberg
variable {K' : Point G → Prop} {r' : Restriction K' H} {C' : Cube D V.omega}
variable {w' : Bilinear G H D}
open Truncation (Forms Quiet)
variable {Y' : GroupCode V} {C₁ : Cube Y' V.omega} {P₄ : Presentation V D.carrier}
  {Q₁ : Presentation V Y'.carrier} {D₁ : Factorial V} {F₁ : Forms Y' D}
open Residue (read readD)
variable {c : V.obj} {D₂ : Factorial V} {s : V.obj}
open Stitch (Late)
variable {y₁ y₂ : Point C₁.H}

abbrev chart (C₁ : Cube Y' V.omega) (Q₁ : Presentation V Y'.carrier) :=
  Q₁.array (V.refl_bound V.omega) C₁.carrier

theorem entry {x : V.obj → Point C₁.H} (a : Family V Z A)
    (h : Sample (chart C₁ Q₁) Z A x) (b : V.mem i V.omega) :
    Sample Q₁ Z A (fun t => C₁.get (x t) i) :=
  plot_congr _ (Q₁.project _ C₁.carrier a h b) (β:=fun t => (C₁.get (x t) i).v)
    (fun t => (C₁.df (h.dg t) (DF.const _ i)).val) (fun _ _ => (point_v (C₁.map _) b).symm)

variable (S₁ : Series D₁ F₁ C₁)
variable {x y : V.obj → Point C₁.H}
theorem partial_plot (ld : Law P₄) (b : ∀ n, (F₁.val n).Borel Q₁ Q₁ P₄) (a : Family V Z A)
    (u : Sample (chart C₁ Q₁) Z A x) (v : Sample (chart C₁ Q₁) Z A y) (n : V.N) :
    Sample P₄ Z A (fun t => S₁.val n (x t) (y t)) := by
  let E (m : V.N) := Signal V Z A P₄.K (fun t => P₄.put (S₁.val m (x t) (y t)).v)
  have h (m : V.N) (i : E m) : Sample P₄ Z A (fun t => S₁.val m (x t) (y t)) :=
    ⟨fun d => (S₁.df (DN.const _ _) (u.dg d) (v.dg d)).val,fun _ _ => Point.mem _,i⟩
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
      (P₄.encode (S₁.df (DN.read (DF.input V).up.up.up) (u.dg (DF.here _))
        (v.dg (DF.here _))).val))
  · unfold E
    simp only [S₁.start]
    exact (P₄.const a D.unit_mem).2.2
  intro k r
  unfold E
  simp only [S₁.step]
  exact (ld.mul a (h _ r) (b _ a (entry a u k.nat) (entry a v k.nat))).2.2

theorem total_plot (ld : Law P₄) (l : Law Q₁) (b : ∀ n, (F₁.val n).Borel Q₁ Q₁ P₄)
    {w : Bilinear C₁.H C₁.H D} (g : Totals S₁ w) (a : Family V Z A)
    (u : Sample (chart C₁ Q₁) Z A x) (v : Sample (chart C₁ Q₁) Z A y)
    (p : ∀ t, Tor (x t)) (q : ∀ t, Tor (y t)) :
    Sample P₄ Z A (fun t => w.val (x t) (y t)) := by
  refine ⟨fun t => (w.df (u.dg t) (v.dg t)).val,fun _ _ => Point.mem _,?_⟩
  intro i k
  have r := Palette.array_law C₁ (V.refl_bound V.omega) l
  let B (j t) := power (x t) (D₁.val (N.read V j)) = 1 ∧
    power (y t) (D₁.val (N.read V j)) = 1 ∧
    V.mem i (P₄.put (S₁.val (N.read V j) (x t) (y t)).v)
  have s := a.some (L₀:=B) (V.refl_bound V.omega) (by
    intro _ _ _ _ j t
    exact (IU16410.DP.eqG (internal_power (u.dg t) (D₁.df (DN.read j))) (DG.const _ _)).both
      ((IU16410.DP.eqG (internal_power (v.dg t) (D₁.df (DN.read j))) (DG.const _ _)).both
        (DP.mem (DF.const _ _) (P₄.encode (S₁.df (DN.read j) (u.dg t) (v.dg t)).val))))
    (fun _ _ => a.both (power_test r a u _) (a.both (power_test r a v _)
      ((partial_plot S₁ ld b a u v _).2.2 i k)))
  apply s.congr
  intro t _
  dsimp only
  constructor
  · rintro ⟨j,_,c,d,e⟩
    rw [g _ _ _ c d]
    exact e
  intro e
  obtain ⟨n,c,d⟩ := Late.now (Late.both (killed D₁ (p t)) (killed D₁ (q t)))
  rw [g _ _ _ c d] at e
  exact ⟨_,n.nat,by unfold B;rw [N.read_val];exact ⟨c,d,e⟩⟩
end TorsionPairs
end Interval
end IU1636.Relative
