import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace InvariantsUniversality.Chapter4.HighTargets

open Set

/-- The points of convergence of a series of nonnegative continuous real functions.
This statement contains neither binary streams nor any particular sequence of costs. -/
def ClosedPartialSums {X : Type*} [TopologicalSpace X] (f : ℕ → X → ℝ) : Prop :=
  (∀ m N : ℕ, IsClosed {x | (∑ i ∈ Finset.range N, f i x) ≤ (m : ℝ)}) ∧
    {x | Summable fun i => f i x} =
      ⋃ m : ℕ, ⋂ N : ℕ, {x | (∑ i ∈ Finset.range N, f i x) ≤ (m : ℝ)}

theorem closedPartialSums {X : Type*} [TopologicalSpace X] (f : ℕ → X → ℝ)
    (hc : ∀ i, Continuous (f i)) (hn : ∀ i x, 0 ≤ f i x) : ClosedPartialSums f := by
  constructor
  · intro m N
    exact isClosed_le (continuous_finsetSum (Finset.range N) (fun i _ => hc i)) continuous_const
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
  constructor
  · intro hs
    -- A real total is used only inside this branch, under the proof hs of summability.
    obtain ⟨m, hm⟩ := exists_nat_ge (∑' i, f i x)
    exact ⟨m, fun N => (hs.sum_le_tsum (Finset.range N) (fun i _ => hn i x)).trans hm⟩
  · rintro ⟨m, hm⟩
    exact summable_of_sum_range_le (fun i => hn i x) hm

theorem ClosedPartialSums.fsigma {X : Type*} [TopologicalSpace X] {f : ℕ → X → ℝ}
    (h : ClosedPartialSums f) :
    ∃ C : ℕ → Set X, (∀ m, IsClosed (C m)) ∧ {x | Summable fun i => f i x} = ⋃ m, C m :=
  ⟨fun m => ⋂ N : ℕ, {x | (∑ i ∈ Finset.range N, f i x) ≤ (m : ℝ)},
    fun m => isClosed_iInter (h.1 m), h.2⟩

end InvariantsUniversality.Chapter4.HighTargets
