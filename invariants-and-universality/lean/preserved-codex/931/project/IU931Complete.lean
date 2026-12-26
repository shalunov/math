import IU931Orbit
import Mathlib.Topology.Baire.CompleteMetrizable

/-! A compatible two-sided invariant metric on a Polish group is complete.
The Baire argument compares its Cauchy sequences, after a common right
translation, with an independent complete compatible metric. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set TopologicalSpace Filter Topology

universe w

section
variable {G : Type w} [Group G] [m : MetricSpace G] [PolishSpace G]

/-- For a Cauchy sequence in the two-sided metric, a single translate
has Cauchy image under any given continuous map to a metric space. -/
private theorem cauchy_translate {Y : Type w} [MetricSpace Y]
    (li : ∀ g a b : G, dist (g * a) (g * b) = dist a b)
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b)
    {a : ℕ → G} (ha : CauchySeq a) (f : G → Y) (hf : Continuous f) :
    ∃ h : G, CauchySeq (fun n => f (a n * h)) := by
  let D (ε : ℝ) := {h : G | ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N,
    dist (f (a p * h)) (f (a q * h)) < ε}
  have dense (ε : ℝ) (hε : 0 < ε) : Dense (interior (D ε)) := by
    apply dense_iff_inter_open.mpr
    rintro U ho ⟨b, hb⟩
    obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp ho b hb
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha r hr
    let y := a N * b
    obtain ⟨δ, hδ, mod⟩ := Metric.continuous_iff.mp hf y (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp ha (δ / 2) (half_pos hδ)
    let k := max M N
    let h := (a k)⁻¹ * y
    have eq : a k * h = y := mul_inv_cancel_left _ _
    refine ⟨h, sub (Metric.mem_ball.mpr ?_), mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨δ / 2, half_pos hδ, ?_⟩)⟩
    · rw [← li (a k), eq, show y = a N * b from rfl, ri]
      exact hN N le_rfl k (le_max_right _ _)
    · intro v hv
      have near (n : ℕ) (hn : M ≤ n) : dist (f (a n * v)) (f y) < ε / 2 := by
        apply mod
        calc
          dist (a n * v) y ≤ dist (a n * v) (a n * h) + dist (a n * h) y :=
            dist_triangle _ _ _
          _ = dist v h + dist (a n) (a k) := by rw [li, ← eq, ri]
          _ < δ / 2 + δ / 2 := add_lt_add (Metric.mem_ball.mp hv) (hM n hn k (le_max_left _ _))
          _ = δ := add_halves _
      refine ⟨M, fun p hp q hq => ?_⟩
      exact (dist_triangle_right _ _ (f y)).trans_lt
        ((add_lt_add (near p hp) (near q hq)).trans_eq (add_halves _))
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have dr : Dense (⋂ n : ℕ, interior (D (r n))) :=
    dense_iInter_of_isOpen (fun _ => isOpen_interior)
      (fun n => dense (r n) (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)))
  obtain ⟨h, hh⟩ := dr.nonempty
  refine ⟨h, Metric.cauchySeq_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := interior_subset (mem_iInter.mp hh n)
  exact ⟨N, fun p hp q hq => (hN p hp q hq).trans hn⟩

theorem tsi_complete
    (li : ∀ g a b : G, dist (g * a) (g * b) = dist a b)
    (ri : ∀ g a b : G, dist (a * g) (b * g) = dist a b) : CompleteSpace G := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro a ha
  obtain ⟨h, hh⟩ := @cauchy_translate G _ m _ G
    (completelyMetrizableMetric G) li ri a ha id continuous_id
  obtain ⟨z, hz⟩ := @cauchySeq_tendsto_of_complete G ℕ
    (completelyMetrizableMetric G).toUniformSpace _
    (complete_completelyMetrizableMetric G) _ hh
  have c : Isometry (fun t : G => t * h⁻¹) := Isometry.of_dist_eq (ri h⁻¹)
  exact ⟨z * h⁻¹, ((c.continuous.tendsto z).comp hz).congr'
    (Eventually.of_forall fun n => mul_inv_cancel_right (a n) h)⟩

end

/-- Retain the given metric and both invariances, now with completeness. -/
theorem AdmitsTSI.complete_metric {G : Type w} [Group G] [t : TopologicalSpace G]
    [PolishSpace G] (h : AdmitsTSI G) :
    ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = t ∧
      @CompleteSpace G m.toUniformSpace ∧
      (∀ a b c : G, m.dist (a * b) (a * c) = m.dist b c) ∧
      (∀ a b c : G, m.dist (b * a) (c * a) = m.dist b c) := by
  obtain ⟨m, eq, li, ri⟩ := h
  subst t
  exact ⟨m, rfl, tsi_complete li ri, li, ri⟩

end InvariantsUniversality.ProductsAndOrbit931
