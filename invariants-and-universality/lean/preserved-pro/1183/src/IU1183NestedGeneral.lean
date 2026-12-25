module
public import IU1183Nested
import all IU1183Nested
import Mathlib.Topology.MetricSpace.HausdorffDistance
@[expose] public section
open Set Function Filter Topology Metric TopologicalSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
open Squeeze
set_option maxHeartbeats 1200000
variable {Y E : Type*} [MetricSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {X : Type*} [MetricSpace X]

/-- Refine any open neighborhood of K by strips along the rays.
The closure nesting and the flat regions on both sides of each strip
give control on neighborhoods of entire fibres of r. -/
theorem nested_general (r : Y × MetricCone E → X) (cr : Continuous r) (K : Set X)
    (hk : IsClosed K) (top : ∀ p, p.2.val.1 = 1 → r p ∈ K)
    (basis : ∀ V : Set (Y × MetricCone E), IsOpen V →
      (∀ p : Y × MetricCone E, p.2.val.1 = 1 → p ∈ V) →
      ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ r ⁻¹' U ⊆ V)
    (O : Set X) (ho : IsOpen O) (ko : K ⊆ O) :
    ∃ (P : ℕ → Set X) (u : ℕ → Y × MetricCone E → ℝ), P 0 = O ∧
      (∀ n, IsOpen (P n)) ∧ (∀ n, K ⊆ P n) ∧ (∀ n, closure (P (n+1)) ⊆ P n) ∧
      (∀ n, Continuous (u n)) ∧ (∀ n p, u n p ∈ Icc (0:ℝ) 1) ∧
      (∀ n p, p.2.val.1 ≤ 1/2 → u n p = 0) ∧
      (∀ n p, r p ∉ P n → u n p = 0) ∧
      (∀ n p, r p ∈ P (n+1) → u n p = 1) ∧
      ∀ n (p q : Y × MetricCone E), p.1=q.1 → ray p.2=ray q.2 →
        p.2.val.1 ≤ q.2.val.1 → u n p ≤ u n q := by
  let W := {U : Set X // IsOpen U ∧ K ⊆ U}
  choose v c a b e f g using fun U : W =>
    strip (r ⁻¹' U.val) (U.2.1.preimage cr) (fun p hp => U.2.2 (top p hp))
  have step (U : W) : ∃ T : W, closure T.val ⊆ U.val ∧
      ∀ p, r p ∈ T.val → v U p = 1 := by
    obtain ⟨L,hL,hkL,hsub⟩ := basis _ isOpen_interior (f U)
    obtain ⟨T,hT,hkT,ht⟩ := normal_exists_closure_subset hk (U.2.1.inter hL)
      (subset_inter U.2.2 hkL)
    exact ⟨⟨T,hT,hkT⟩,fun _ h => (ht h).1,fun _ h =>
      (show _ ∈ {z | v U z = 1} from interior_subset (hsub (ht (subset_closure h)).2))⟩
  choose next sub one using step
  let s : ℕ → W := Nat.rec ⟨O,ho,ko⟩ (fun _ => next)
  exact ⟨fun n => (s n).val,fun n => v (s n),rfl,fun n => (s n).2.1,
    fun n => (s n).2.2,fun n => sub (s n),fun n => c (s n),fun n => a (s n),
    fun n => b (s n),fun n => e (s n),fun n => one (s n),fun n => g (s n)⟩

#check nested_general
#print axioms nested_general
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Vertical
end
