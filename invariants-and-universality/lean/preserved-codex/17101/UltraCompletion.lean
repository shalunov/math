import HostCategory
import Mathlib.Topology.Algebra.GroupCompletion

/-!
Completion of a totally bounded bi-invariant metric group. Mathlib's completion
of uniform groups uses additive notation and does not require commutativity.
-/

namespace IU17101

open UniformSpace InvariantsUniversality.LCLower

private theorem uniform_of_invariant {X : Type} [Group X] [MetricSpace X]
    (hl : ∀ a x y : X, dist (a * x) (a * y) = dist x y)
    (hr : ∀ a x y : X, dist (x * a) (y * a) = dist x y) :
    IsUniformAddGroup (Additive X) := by
  apply IsUniformAddGroup.mk'
  · change UniformContinuous (fun p : X × X => p.1 * p.2)
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, ?_⟩
    intro p q hpq
    rw [Prod.dist_eq, max_lt_iff] at hpq
    apply lt_of_le_of_lt (dist_triangle _ (q.1 * p.2) _)
    rw [hr, hl]
    exact (add_lt_add hpq.1 hpq.2).trans_eq (add_halves ε)
  · change UniformContinuous (fun x : X => x⁻¹)
    apply Isometry.uniformContinuous
    rw [isometry_iff_dist_eq]
    intro x y
    rw [← hl y, ← hr x, mul_inv_cancel, one_mul, inv_mul_cancel_right, dist_comm]

private theorem compact_of_totallyBounded {X : Type} [MetricSpace X]
    (ht : TotallyBounded (Set.univ : Set X)) : CompactSpace (Completion X) := by
  have h := (ht.image (Completion.uniformContinuous_coe X)).closure
  rw [Set.image_univ, Completion.denseRange_coe.closure_range] at h
  exact isCompact_univ_iff.mp (isCompact_iff_totallyBounded_isComplete.mpr ⟨h, isComplete_univ⟩)

private theorem completion_eligible {A : Type} [AddGroup A] [MetricSpace A]
    [IsUniformAddGroup A] [CompactSpace (Completion A)]
    (hb : ∀ x y : A, dist x y ≤ 1)
    (hl : ∀ a x y : A, dist (a + x) (a + y) = dist x y)
    (hr : ∀ a x y : A, dist (x + a) (y + a) = dist x y) :
    Eligible (Multiplicative (Completion A)) := by
  let _ : CompactSpace (Multiplicative (Completion A)) := ‹CompactSpace (Completion A)›
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · change ∀ x y : Completion A, dist x y ≤ 1
    intro x y
    refine Completion.induction_on₂ x y
      (isClosed_le (continuous_fst.dist continuous_snd) continuous_const) ?_
    intro u v
    rw [Completion.dist_eq]
    exact hb u v
  · change ∀ a x y : Completion A, dist (a + x) (a + y) = dist x y
    intro a x y
    refine Completion.induction_on₃ a x y ?_ ?_
    · exact isClosed_eq ((continuous_fst.add continuous_snd.fst).dist
        (continuous_fst.add continuous_snd.snd)) (continuous_snd.fst.dist continuous_snd.snd)
    · intro u v w
      rw [← Completion.coe_add, ← Completion.coe_add, Completion.dist_eq, Completion.dist_eq]
      exact hl u v w
  · change ∀ a x y : Completion A, dist (x + a) (y + a) = dist x y
    intro a x y
    refine Completion.induction_on₃ a x y ?_ ?_
    · exact isClosed_eq ((continuous_snd.fst.add continuous_fst).dist
        (continuous_snd.snd.add continuous_fst)) (continuous_snd.fst.dist continuous_snd.snd)
    · intro u v w
      rw [← Completion.coe_add, ← Completion.coe_add, Completion.dist_eq, Completion.dist_eq]
      exact hr u v w

/-- The metric completion is a compact host, and the canonical homomorphism
embeds the given group isometrically with dense range. -/
theorem compact_completion (X : Type) [Group X] [MetricSpace X] [IsTopologicalGroup X]
    (hb : ∀ x y : X, dist x y ≤ 1)
    (hl : ∀ a x y : X, dist (a * x) (a * y) = dist x y)
    (hr : ∀ a x y : X, dist (x * a) (y * a) = dist x y)
    (ht : TotallyBounded (Set.univ : Set X)) :
    ∃ K : MG, CompactSpace K ∧ ∃ f : X →* K, Isometry f ∧ DenseRange f := by
  let _ := uniform_of_invariant hl hr
  let _ : CompactSpace (Completion (Additive X)) :=
    compact_of_totallyBounded (X := Additive X) ht
  let K : MG := ⟨Multiplicative (Completion (Additive X)), inferInstance, inferInstance,
    completion_eligible (A := Additive X) hb hl hr⟩
  let f : X →* K := AddMonoidHom.toMultiplicative (Completion.toCompl (α := Additive X))
  refine ⟨K, ‹CompactSpace (Completion (Additive X))›, f, isometry_iff_dist_eq.mpr ?_, ?_⟩
  · exact fun x y => Completion.dist_eq (Additive.ofMul x) (Additive.ofMul y)
  · exact Completion.denseRange_coe (α := Additive X)

end IU17101
