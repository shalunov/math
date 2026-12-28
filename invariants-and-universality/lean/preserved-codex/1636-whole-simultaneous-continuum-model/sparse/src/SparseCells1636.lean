import ChartsRelative1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}

theorem finite_below (b : V.AtMost X Y) (f : FiniteSet V Y) : FiniteSet V X := by
  obtain ⟨n,h,e⟩ := f
  exact finite_of_le (IU16410.ZFCModel.trans b (IU16410.small_of_equinum e)) h

structure Subsets (V : ZFCModel.{0}) (K F : V.obj) : Prop where
  low : V.AtMost F V.omega
  iff : ∀ x, V.mem x F ↔ V.sub x K ∧ FiniteSet V x

theorem subsets (b : V.AtMost K V.omega) : ∃ F, Subsets V K F := by
  obtain ⟨F,h,g⟩ := finite_subsets (omegaInf V) b
  exact ⟨F,h,g⟩

def cell (P' : Presentation V X) (i x : V.obj) :=
  ∀ k, V.mem k (π₀ V i) → (V.mem k (P'.put x) ↔ V.mem k (π₁ V i))

theorem cellD (P' : Presentation V X) : Internal2 V (cell P') := by
  intro _ _ _ _ u v
  apply DP.every
  exact (DP.mem (DF.here _) (fieldDF _ false u.up)).imp
    ((DP.mem (DF.here _) (P'.encode v.up)).iff (DP.mem (DF.here _) (fieldDF _ true u.up)))

abbrev Base (V : ZFCModel.{0}) (F : V.obj) := cross V F F
theorem low (s : Subsets V K F) : V.AtMost (Base V F) V.omega :=
  product_low (cross_spec V _ _) (omegaInf V) s.low s.low

theorem in_cell (s : Subsets V P'.K F) (p : V.mem i (Base V F))
    (a : Family V Z A) (d : P'.Plot Z A α) :
    Event V Z A (fun t => cell P' i (α t)) := by
  obtain ⟨U,W,h,_,rfl⟩ := (cross_spec V _ _ _).mp p
  obtain ⟨b,f⟩ := (s.iff U).mp h
  unfold cell
  simp only [π₀_pair,π₁_pair]
  apply a.every (finite_low f (omegaInf V))
  · exact fun k t => (DP.mem k (P'.encode (d.1 t))).iff (DP.mem k (DF.const _ _))
  exact fun _ u => iff_event a (d.2.2 _ (b _ u)) (constant a _)

theorem witness (P' : Presentation V X) (i : V.mem x X) (j : V.mem y X) (n : y ≠ x) :
    ∃ k, V.mem k P'.K ∧ ¬ (V.mem k (P'.put y) ↔ V.mem k (P'.put x)) := by
  by_contra h
  exact n (P'.injective j i (sub_ext (P'.codes _ j) (P'.codes _ i)
    fun k a => Classical.byContradiction fun e => h ⟨k,a,e⟩))
end Sparse
end Interval
end IU1636.Relative
