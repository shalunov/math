module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- The actual pointwise (possibly unbounded) coordinate multiplier
is closed in the product L² topology. Two synchronized a.e. subsequences
avoid any unjustified use of continuity of the multiplication operator. -/
theorem lp_coordinate_multiplier_closed {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (q : X→ℝ) {u v : Lp ℝ 2 μ} {a b : ℕ→Lp ℝ 2 μ}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (h : ∀ n, ∀ᵐ x ∂μ,b n x=q x*a n x) :
    ∀ᵐ x ∂μ, v x=q x*u x := by
  obtain ⟨i,hi,hI⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  have hB := (tendstoInMeasure_of_tendsto_Lp hb).comp hi.tendsto_atTop
  obtain ⟨j,hj,hJ⟩ := hB.exists_seq_tendsto_ae
  have hAll : ∀ᵐ x ∂μ, ∀ n,b n x=q x*a n x := ae_all_iff.mpr h
  filter_upwards [hAll,hI,hJ] with x hx hu hv
  have hA : Tendsto (fun n=>a (i (j n)) x) atTop (𝓝 (u x)) := hu.comp hj.tendsto_atTop
  have he : (fun n=>b (i (j n)) x)=(fun n=>q x*a (i (j n)) x) :=
    funext (fun n=>hx (i (j n)))
  change Tendsto (fun n=>b (i (j n)) x) atTop (𝓝 (v x)) at hv
  rw [he] at hv
  exact tendsto_nhds_unique hv (tendsto_const_nhds.mul hA)

/-- Adapter for the genuine weighted coherent graph core. Both arrows out
of the occupation graph coordinate are bounded, while multiplication in
physical space itself is not assumed bounded or everywhere defined. -/
theorem lp_multiplier_of_dense_graph_coordinate {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X}
    (q : X→ℝ) (A C : E→L[ℝ] Lp ℝ 2 μ) {S : Set E} (hd : Dense S)
    (h : ∀ z∈S, ∀ᵐ x ∂μ,C z x=q x*A z x) (z : E) :
    ∀ᵐ x ∂μ, C z x=q x*A z x := by
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.mp (hd z)
  exact lp_coordinate_multiplier_closed q
    (A.continuous.continuousAt.tendsto.comp hlim)
    (C.continuous.continuousAt.tendsto.comp hlim)
    (fun n=>h (s n) (hs n))

end SKFock

#print axioms SKFock.lp_coordinate_multiplier_closed
#print axioms SKFock.lp_multiplier_of_dense_graph_coordinate
