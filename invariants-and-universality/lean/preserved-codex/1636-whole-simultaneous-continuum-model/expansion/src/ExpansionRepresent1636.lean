import ExpansionAlgebra1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Expansion
open Multiplication Language
open IU16410 (Sets)
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}

theorem run_closed (h : Chart V.toSets L X H) : Equations.Closed V L X (run V.toSets H) :=
  fun _ l _ _ a b => ((chart_map.mp h).2 _ (pair_mem l (pair_mem a b))).1

theorem to_algebra (g : Ground V.toSets K A B e) (s : Alphabet V.toSets K L)
    (h : Fits V.toSets K A B e L E X o H M) :
    Algebra V K A B e L E X o (act V H) ∧ Represents V X M (act V H V.empty) := by
  obtain ⟨p,q,z,y,u,v⟩ := h
  have c := displays p
  have r := compare (μ:=run V.toSets H) s z c.closed (fun _ _ _ l a b => (c.atSlot l a b).symm)
  refine ⟨⟨s,actDF V H,c.closed,z,reflect r g u,?_⟩,q,?_⟩
  · exact (equations (fun _ l _ _ a b => c.atSlot l a b)).mp v
  intro x t a b
  exact (y x t a b).trans (c.atSlot (symbol_mul s) a b)

theorem from_algebra (g : Ground V.toSets K A B e) (h : Algebra V K A B e L E X o μ) :
    ∃ H M, Fits V.toSets K A B e L E X o H M ∧ Represents V X M (μ V.empty) := by
  obtain ⟨H,c⟩ := make_chart h.df h.closed
  obtain ⟨M,v⟩ := tabulate (binary h.df V.empty) h.prod
  have t := compare (μ:=μ) h.alphabet h.mem (run_closed c.chart) c.atSlot
  refine ⟨H,M,⟨c.chart,v.table,h.mem,?_,reflect t g h.laws,?_⟩,v⟩
  · intro x y a b
    exact (v.same a b).trans (c.atSlot (symbol_mul h.alphabet) a b).symm
  exact (equations (fun _ l _ _ a b => c.atSlot l a b)).mpr h.eqs

theorem Algebra.into {H : V.obj} (h : Algebra V K A B e L E X o μ)
    (g : Ground V.toSets K A B e) (r : Covers V.toSets K A B e L E H)
    (b : V.AtMost X V.omegaTwo) :
    ∃ W, V.mem W H ∧ ∃ f, Embeds V X (μ V.empty) W f := by
  obtain ⟨J,M,a,c⟩ := from_algebra g h
  obtain ⟨Y,N,y,f⟩ := r.2 _ _ _ _ a b
  refine ⟨_,y,(c.hom (ambient r.1 _ y).1).mp ?_⟩
  rw [obj,π₀_pair,π₁_pair]
  exact f

end Expansion
end Interval
end IU1636.Relative
