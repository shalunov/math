module
public import IU1183Choice
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
@[expose] public section

namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Function Filter Topology
set_option maxHeartbeats 650000

/-- The product topology is exactly the topology of total disagreement.
A finite subfamily covers all but arbitrarily small base mass. -/
theorem tail_homeomorph {I X Z : Type*} [Countable I] [MeasurableSpace X] [MetricSpace Z]
    {μ : Measure X} [IsFiniteMeasure μ] {Y : I → Type*} [∀ i, MetricSpace (Y i)]
    {B : I → Set X} (mb : ∀ i, MeasurableSet (B i)) (ha : ∀ᵐ x ∂μ, ∃ i, x ∈ B i)
    (T : (∀ i, Y i) → Z) (ht : Surjective T)
    (hd : ∀ y z, ∃ D : Set X, MeasurableSet D ∧ dist (T y) (T z) = 2 * μ.real D ∧
      ∀ i, dist (y i) (z i) = (μ.restrict (B i)).real D) :
    ∃ e : (∀ i, Y i) ≃ₜ Z, ∀ y, e y = T y := by
  classical
  have hcoord (y z : ∀ i, Y i) (i : I) : dist (y i) (z i) ≤ dist (T y) (T z) := by
    obtain ⟨D,_,h,hD⟩ := hd y z
    rw [hD,measureReal_restrict_apply' (mb i),h,two_mul]
    exact (measureReal_mono inter_subset_left).trans (le_add_of_nonneg_right measureReal_nonneg)
  have hi : Injective T := by
    intro y z h
    funext i
    have h' := hcoord y z i
    rw [h,dist_self] at h'
    exact dist_eq_zero.mp (le_antisymm h' dist_nonneg)
  let e := Equiv.ofBijective T ⟨hi,ht⟩
  have hinv : Continuous e.symm := by
    apply continuous_pi
    intro i
    apply LipschitzWith.continuous (K := 1)
    rw [lipschitzWith_iff_dist_le_mul]
    intro z w
    rw [NNReal.coe_one,one_mul]
    exact (hcoord (e.symm z) (e.symm w) i).trans_eq
      (congrArg₂ dist (e.apply_symm_apply z) (e.apply_symm_apply w))
  let U (t : Finset I) := ⋃ i ∈ t, B i
  have hm : Monotone U := fun _ _ h => iUnion₂_mono' fun j hj => ⟨j,h hj,Subset.rfl⟩
  have hcover : μ.real (⋃ t, U t) = μ.real univ := by
    apply measureReal_congr
    filter_upwards [ha] with x hx
    obtain ⟨i,hi⟩ := hx
    exact propext ⟨fun _ => mem_univ x,fun _ => mem_iUnion.mpr
      ⟨{i},mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self i,hi⟩⟩⟩
  have htend : Tendsto (fun t => μ.real (U t)) atTop (𝓝 (μ.real univ)) := by
    rw [← hcover]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop (μ := μ) hm)
  have hT : Continuous T := by
    rw [continuous_iff_continuousAt]
    intro y
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hδ : 0 < ε / 4 := by positivity
    obtain ⟨t,ht⟩ := (htend.eventually (lt_mem_nhds (sub_lt_self (μ.real univ) hδ))).exists
    have hsmall : μ.real (U t)ᶜ < ε / 4 := by
      have mU : MeasurableSet (U t) := t.measurableSet_biUnion (fun i _ => mb i)
      rw [measureReal_compl mU]
      exact sub_lt_comm.mp ht
    let F (z : ∀ i, Y i) := ∑ i ∈ t, dist (z i) (y i)
    have hc : Continuous F :=
      continuous_finsetSum t fun i _ => (continuous_apply i).dist continuous_const
    have hFy : F y < ε / 4 := by simpa [F] using hδ
    filter_upwards [(hc.tendsto y).eventually (gt_mem_nhds hFy)] with z hz
    obtain ⟨D,_,hdz,hD⟩ := hd z y
    have hs : D ⊆ (U t)ᶜ ∪ ⋃ i ∈ t, D ∩ B i := by
      intro x hx
      by_cases hxU : x ∈ U t
      · obtain ⟨i,hi,hxB⟩ := mem_iUnion₂.mp hxU
        exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,hx,hxB⟩)
      · exact Or.inl hxU
    have hb : μ.real D ≤ μ.real (U t)ᶜ + F z := by
      refine (measureReal_mono hs (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans ?_)
      refine add_le_add le_rfl ((measureReal_biUnion_finset_le t (fun i => D ∩ B i)).trans ?_)
      apply Finset.sum_le_sum
      intro i _
      rw [hD,measureReal_restrict_apply' (mb i)]
    rw [hdz]
    change F z < ε / 4 at hz
    linarith
  exact ⟨⟨e,hT,hinv⟩,fun _ => rfl⟩

#print axioms tail_homeomorph
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
