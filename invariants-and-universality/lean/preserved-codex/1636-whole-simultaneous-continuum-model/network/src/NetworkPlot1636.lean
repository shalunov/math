import NetworkCommutes1636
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
namespace Network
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
open FiniteForm (Axis Form Word Aligned Pool Input pooled feed)
open Discrete (Words Action)
variable {h g c b B₀ R₀ F₀ S₀ : V.obj}

namespace Machine
variable {A' : V.obj} (D : Machine V A b)

theorem project (w : V.mem i D.P.W) {x : V.obj → Point D.B.H} (z : Family V Z A')
    (h : Sample D.PP Z A' x) :
    Sample D.T.P Z A' (fun t => D.B.get (x t) i) :=
  plot_congr _ (D.T.P.project D.P.small D.B.carrier z h w)
    (β:=fun t => (D.B.get (x t) i).v)
    (fun t => (D.B.df (h.dg t) (DF.const _ i)).val) (fun _ _ => (point_v (D.B.map _) w).symm)

theorem measurable (j : V.mem a A) (z : Family V Z A') (u : InternalFn V α)
    (f : ∀ i, V.mem i V.omega → Sample D.PP Z A' (fun t => Point.read D.B.H (V.ev (α t) i))) :
    Sample D.PP Z A' (fun t => D.out a (α t)) := by
  have bi : InternalFn V (fun t => (D.out a (α t)).v) :=
    fun t => (D.outD (DF.const _ _) (u t)).val
  apply D.T.P.assemble D.P.small D.B.carrier bi (fun _ _ => D.B.map _)
  intro w k
  have h : Sample (chart D.C D.T.P) Z A' (fun t => D.row a (α t) w) := by
    apply samples (C:=D.C) (fun t => (D.rowD (DF.const _ _) (u t) (DF.const _ _)).val)
    intro i
    simp only [row,at_assemble D.C (D.cells _ _ _)]
    exact D.project (child_mem D.P j i.nat k) z (f _ i.nat)
  have l := FiniteForm.measurable D.C D.T.t D.T.borel z h (size V b a)
  refine plot_congr _ l (fun t => (bi t).ev (DF.const _ _)) ?_
  intro t _
  change (D.value a (α t) w).v = _
  rw [←D.out_at _ _ k]
  exact point_v (D.B.map _) k
end Machine

end Network
end Interval
end IU1636.Relative
