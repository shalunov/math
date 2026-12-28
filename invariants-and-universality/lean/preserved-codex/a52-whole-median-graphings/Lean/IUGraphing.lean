import IUBorelChains
import IUDimension
import BorelProof.Exhaustion
import LNEnumerate
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-!
Locally finite Borel graphs, uniform degree bounds, and the partition
definition of Borel asymptotic dimension for the extended path metric.
All quantifiers over vertices refer to the original standard Borel space.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]

def DegreeBound (G : SimpleGraph X) :=
  ∃ N : ℕ, ∀ x, ∃ s : Finset X, (∀ y, G.Adj x y → y ∈ s) ∧ s.card ≤ N

structure BG (G : SimpleGraph X) : Prop where
  adj : BorelRel G.Adj
  fin : ∀ x, (G.neighborSet x).Finite

theorem DegreeBound.bg (bd : DegreeBound G) (adj : BorelRel G.Adj) : BG G := by
  obtain ⟨_,v⟩ := bd
  refine ⟨adj,?_⟩
  intro x
  obtain ⟨s,h,_⟩ := v x
  exact s.finite_toSet.subset (fun y e => h y e)

def BAsdimLE (G : SimpleGraph X) (D : ℕ) :=
  ∀ r : ℕ, 0 < r → ∃ b E, BorelRel E ∧ Partition G D r b E

def asdimB (G : SimpleGraph X) := dimension (BAsdimLE G)

theorem BAsdimLE.forget {D : ℕ} (e : BAsdimLE G D) : AsdimLE G D := by
  intro r hr
  obtain ⟨b,E,_,h⟩ := e r hr
  exact ⟨b,E,h⟩

theorem Partition.finite {r b D : ℕ} {E : X → X → Prop}
    (e : Partition G D r b E) (B : BG G) (h : BorelRel E) : FiniteBorel E := by
  let : G.LocallyFinite := fun x => (B.fin x).fintype
  exact ⟨e.eqv,h,fun x => (ball_fin G b x).subset (fun y => e.bounded x y)⟩

omit [MeasurableSpace X] in
theorem reach_iff {x y : X} : G.Reachable x y ↔ ∃ r, Near G r x y :=
  ⟨fun e => ⟨_,e.coe_dist_eq_edist.symm.le⟩,fun ⟨_,a⟩ => near_reach a⟩

omit [MeasurableSpace X] in
theorem near_zero {x y : X} : Near G 0 x y ↔ x = y := by simp [Near]

namespace BG
variable (B : BG G)

abbrev lf : G.LocallyFinite := fun x => (B.fin x).fintype

include B

theorem finite_ball (n : ℕ) (x : X) : {y | Near G n x y}.Finite := by
  let := B.lf
  exact ball_fin _ _ _

def ball (n : ℕ) (x : X) := (B.finite_ball n x).toFinset

@[simp] theorem ball_iff {n : ℕ} {x y : X} : y ∈ B.ball n x ↔ Near G n x y :=
  (B.finite_ball _ _).mem_toFinset

theorem count (x : X) : {y | G.Reachable x y}.Countable := by
  have e : {y | G.Reachable x y} = ⋃ n : ℕ, {y | Near G n x y} := by
    ext; simp [reach_iff]
  rw [e]
  exact Set.countable_iUnion (fun n => (B.finite_ball n x).countable)

theorem uniform (bd : DegreeBound G) (r : ℕ) : ∃ m, ∀ x, (B.ball r x).card ≤ m := by
  obtain ⟨N,hN⟩ := bd
  induction r with
  | zero =>
    refine ⟨1,fun x => ?_⟩
    have eq : B.ball 0 x = {x} := by ext; simp [near_zero,eq_comm]
    rw [eq,card_singleton]
  | succ n ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨N*m+1,fun x => ?_⟩
    obtain ⟨s,hs,cs⟩ := hN x
    have sub : B.ball (n+1) x ⊆ insert x (s.biUnion (B.ball n)) := by
      intro y hy
      rcases near_succ.mp (B.ball_iff.mp hy) with rfl|⟨v,e,q⟩
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨v,hs v e,B.ball_iff.mpr q⟩)
    apply ((card_le_card sub).trans (card_insert_le _ _)).trans
    apply Nat.succ_le_succ
    apply card_biUnion_le.trans
    apply le_trans _ (Nat.mul_le_mul_right _ cs)
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (s:=s) (fun i _ => h i))

variable [StandardBorelSpace X]

theorem quant : Quant G := by
  let := B.lf
  intro Y mY sY v hv P hp
  exact LF.quantLF (G:=G) B.adj v hv P hp

theorem near (n : ℕ) : BorelRel (Near G n) := meas_near B.quant B.adj n

theorem reach : BorelRel G.Reachable :=
  (borel_ex fun n => B.near n).congr (fun _ => reach_iff.symm)

theorem chains (r : ℕ) {S : Set X} (h : MeasurableSet S) : BorelRel (F G r S) := by
  let := B.lf
  exact LF.measF B.adj r h

theorem widen (r : ℕ) {S : Set X} (h : MeasurableSet S) : MeasurableSet (thick G r S) := by
  let := B.lf
  exact LF.measThick B.adj r h

theorem enumEx : ∃ e : ℕ → X → X, (∀ i, Measurable (e i)) ∧
    ∀ x y, G.Reachable x y ↔ ∃ i, e i x = y :=
  LusinNovikov.exists_total_borel_enumerator B.reach B.count (fun x => ⟨x,.rfl⟩)

def atIndex (i : ℕ) := B.enumEx.choose i

theorem index_meas (i : ℕ) : Measurable (B.atIndex i) := B.enumEx.choose_spec.1 i

theorem index_iff (x y : X) : G.Reachable x y ↔ ∃ i, B.atIndex i x = y :=
  B.enumEx.choose_spec.2 x y

theorem index_reach (i : ℕ) (x : X) : G.Reachable x (B.atIndex i x) :=
  (B.index_iff x _).mpr ⟨i,rfl⟩

end BG
end IUMedian
