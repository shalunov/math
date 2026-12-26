import TestDefs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Topology.Algebra.Order.Archimedean

/-! Density and weight estimates for the completed guests of §17.9. -/
namespace IU179

universe u
open TopologicalSpace Set
open scoped Cardinal

private theorem countRationalPairs {ι : Type u} {θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) (hi : #ι ≤ θ) : #(ι × ℚ) ≤ θ := by
  rw [Cardinal.mk_prod, Cardinal.mkRat, Cardinal.lift_uzero, Cardinal.lift_aleph0]
  exact (mul_le_mul' hi hθ).trans_eq (Cardinal.mul_eq_self hθ)

/-- All rational-radius balls with centers in a small dense set form a small basis. -/
theorem weightFromDense {E : Type u} [MetricSpace E] {θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) {s : Set E} (hs : Dense s) (h : #s ≤ θ) : WeightAtMost E θ := by
  let B (t : s × ℚ) := Metric.ball t.1.val (t.2 : ℝ)
  refine ⟨range B, ?_, Cardinal.mk_range_le.trans (countRationalPairs hθ h)⟩
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨t, rfl⟩
    exact Metric.isOpen_ball
  · intro x U hx hU
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    obtain ⟨q, hq, he⟩ := exists_rat_btwn (half_pos hε)
    obtain ⟨y, hy, ys⟩ := Metric.dense_iff.mp hs x q hq
    refine ⟨B (⟨y, ys⟩, q), mem_range_self _, Metric.mem_ball_comm.mpr hy,
      (Metric.ball_subset_ball' ?_).trans hsub⟩
    exact (add_lt_add he ((Metric.mem_ball.mp hy).trans he)).le.trans_eq (add_halves ε)

/-- Finite rational linear combinations suffice even when the real scalar field
has cardinality greater than θ. The spanning family need only have dense span. -/
theorem densityOfSpan {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {ι : Type u} (hi : #ι ≤ θ) (v : ι → E)
    (hv : Dense (Submodule.span ℝ (Set.range v) : Set E)) :
    ∃ s : Set E, Dense s ∧ #s ≤ θ := by
  let f (l : List (ι × ℚ)) : E := (l.map (fun t => (t.2 : ℝ) • v t.1)).sum
  let S := range f
  have hs : #S ≤ θ := Cardinal.mk_range_le.trans ((Cardinal.mk_list_le_max _).trans
    (max_le hθ (countRationalPairs hθ hi)))
  have hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S := by
    rintro _ ⟨l, rfl⟩ _ ⟨r, rfl⟩
    exact ⟨l ++ r, by simp only [f, List.map_append, List.sum_append]⟩
  have hspan : (Submodule.span ℝ (Set.range v) : Set E) ⊆ closure S := by
    intro x hx
    suffices ∀ a : ℝ, a • x ∈ closure S by simpa only [one_smul] using this 1
    refine Submodule.span_induction (p := fun x _ => ∀ a : ℝ, a • x ∈ closure S)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩ a
      have hc : Continuous (fun r : ℝ => r • v i) := continuous_id.smul continuous_const
      refine map_mem_closure (f := fun r : ℝ => r • v i) hc (Rat.denseRange_cast a) ?_
      rintro _ ⟨q, rfl⟩
      exact ⟨[(i, q)], by simp [f]⟩
    · intro a
      rw [smul_zero]
      exact subset_closure ⟨[], rfl⟩
    · intro x y _ _ hx hy a
      rw [smul_add]
      exact map_mem_closure₂ (f := (· + ·)) continuous_add (hx a) (hy a) hadd
    · intro b x _ hx a
      rw [smul_smul]
      exact hx _
  exact ⟨S, Dense.of_closure (hv.mono hspan), hs⟩

end IU179

#print axioms IU179.weightFromDense
#print axioms IU179.densityOfSpan
