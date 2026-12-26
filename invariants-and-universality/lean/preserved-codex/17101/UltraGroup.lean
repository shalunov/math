import HostCategory
import Mathlib.Topology.Algebra.SeparationQuotient.Basic

/-!
## The bounded metric ultraproduct

The coordinatewise group carries the pseudometric obtained by taking an ultrafilter
limit of each distance. Its separation quotient identifies exactly the pairs at
limiting distance zero.
-/
namespace IU17101

open Filter Topology

/-- Both group operations are continuous for a bi-invariant pseudometric. -/
theorem topGroup_of_biinvariant {A : Type} [Group A] [PseudoMetricSpace A]
    (hl : ∀ a x y : A, dist (a * x) (a * y) = dist x y)
    (hr : ∀ a x y : A, dist (x * a) (y * a) = dist x y) : IsTopologicalGroup A where
  continuous_mul := by
    apply Metric.continuous_iff.mpr
    intro p ε hε
    refine ⟨ε / 2, half_pos hε, fun q hq => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    apply lt_of_le_of_lt (dist_triangle (q.1 * q.2) (p.1 * q.2) (p.1 * p.2))
    rw [hr, hl]
    exact (add_lt_add hq.1 hq.2).trans_eq (add_halves ε)
  continuous_inv := by
    have hi : Isometry (fun x : A => x⁻¹) := by
      apply Isometry.of_dist_eq
      intro x y
      rw [← hl x, mul_inv_cancel, ← hr y 1, one_mul, inv_mul_cancel_right, dist_comm]
    exact hi.continuous

/-- Pass to the metric quotient in an abstract group, so that the product topology
on a particular presentation plays no role in the quotient construction. -/
private theorem metric_quotient (A : Type) [Group A] [PseudoMetricSpace A]
    (hb : ∀ x y : A, dist x y ≤ 1)
    (hl : ∀ a x y : A, dist (a * x) (a * y) = dist x y)
    (hr : ∀ a x y : A, dist (x * a) (y * a) = dist x y) :
    ∃ (X : Type) (_g : Group X) (_m : MetricSpace X) (q : A →* X),
      Function.Surjective q ∧ (∀ x y : A, dist (q x) (q y) = dist x y) ∧
      (∀ x y : X, dist x y ≤ 1) ∧ IsTopologicalGroup X ∧
      (∀ a x y : X, dist (a * x) (a * y) = dist x y) ∧
      (∀ a x y : X, dist (x * a) (y * a) = dist x y) := by
  have : IsTopologicalGroup A := topGroup_of_biinvariant hl hr
  refine ⟨SeparationQuotient A, inferInstance, inferInstance, SeparationQuotient.mkMonoidHom,
    SeparationQuotient.surjective_mk, SeparationQuotient.dist_mk, ?_, inferInstance, ?_, ?_⟩
  · exact SeparationQuotient.surjective_mk.forall₂.mpr hb
  · exact SeparationQuotient.surjective_mk.forall₃.mpr hl
  · exact SeparationQuotient.surjective_mk.forall₃.mpr hr

/-- The quotient map is a surjective homomorphism from the full direct product,
and all distances in its target are ultrafilter limits of coordinate distances. -/
theorem ultra_group {I : Type} (U : Ultrafilter I) (G : I → MG) :
    ∃ (X : Type) (_g : Group X) (_m : MetricSpace X) (q : (∀ i, G i) →* X),
      Function.Surjective q ∧
      (∀ x y : ∀ i, G i, Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist (q x) (q y)))) ∧
      (∀ x y : X, dist x y ≤ 1) ∧ IsTopologicalGroup X ∧
      (∀ a x y : X, dist (a * x) (a * y) = dist x y) ∧
      (∀ a x y : X, dist (x * a) (y * a) = dist x y) := by
  have hlim (x y : ∀ i, G i) :
      ∃ d ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun i => dist (x i) (y i)) U (𝓝 d) := by
    apply isCompact_Icc.ultrafilter_le_nhds' (U.map fun i => dist (x i) (y i))
    exact Ultrafilter.mem_map.mpr (Ultrafilter.mem_coe.mp
      (Eventually.of_forall fun i => ⟨dist_nonneg, (G i).eligible.bounded (x i) (y i)⟩))
  choose d hb hd using hlim
  let m : PseudoMetricSpace (∀ i, G i) :=
    { dist := d
      dist_self := fun x => tendsto_nhds_unique (hd x x)
        (Tendsto.congr (fun i => (dist_self (x i)).symm) tendsto_const_nhds)
      dist_comm := fun x y => tendsto_nhds_unique (hd x y)
        (Tendsto.congr (fun i => dist_comm (y i) (x i)) (hd y x))
      dist_triangle := fun x y z => le_of_tendsto_of_tendsto (hd x z) ((hd x y).add (hd y z))
        (Eventually.of_forall fun i => dist_triangle (x i) (y i) (z i)) }
  have hl (a x y : ∀ i, G i) : d (a * x) (a * y) = d x y :=
    tendsto_nhds_unique (hd (a * x) (a * y))
      (Tendsto.congr (fun i => ((G i).eligible.left (a i) (x i) (y i)).symm) (hd x y))
  have hr (a x y : ∀ i, G i) : d (x * a) (y * a) = d x y :=
    tendsto_nhds_unique (hd (x * a) (y * a))
      (Tendsto.congr (fun i => ((G i).eligible.right (a i) (x i) (y i)).symm) (hd x y))
  obtain ⟨X, g, metric, q, hq, hdist, hrest⟩ :=
    @metric_quotient (∀ i, G i) _ m (fun x y => (hb x y).2) hl hr
  refine ⟨X, g, metric, q, hq, ?_, hrest⟩
  intro x y
  rw [hdist]
  exact hd x y

end IU17101
