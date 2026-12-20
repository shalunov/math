module
public import SKR102OrderedGraphClosed
public import SKCurrentMonotonicity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open RandomCurrent

variable {Γ β : ℝ} {J L : Kern}

/-- Actual marked quantum covariance is monotone on the ferromagnetic
cone, by the original finite positive current monotonicity theorem
applied to each exact physical pin law, then the genuine ring limit. -/
theorem r102_ring_cov_monotone (hg : 0 < Γ) (hb : 0 < β)
    (hL : ∀ᵐ u ∂clock2, 0 ≤ L u) (hLJ : ∀ᵐ u ∂clock2, L u ≤ J u)
    {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    r102RingCov Γ β L (x,z) ≤ r102RingCov Γ β J (x,z) := by
  have hJ : ∀ᵐ u ∂clock2, 0 ≤ J u := by
    filter_upwards [hL,hLJ] with u nu leu
    exact nu.trans leu
  have m {x z : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1) :
      r102RingCov Γ β L (x,z) ≤ r102RingCov Γ β J (x,z) := by
    apply le_of_tendsto_of_tendsto
      (r102_mesh_cov_limit hg.le hb L (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hz))
      (r102_mesh_cov_limit hg.le hb J (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hz))
    refine Eventually.of_forall fun k => ?_
    obtain ⟨u,l,hs⟩ := r102_sorted_grid_nonempty k
    obtain ⟨i,hi⟩ := r102_grid_cell_exists k hx
    obtain ⟨j,hj⟩ := r102_grid_cell_exists k hz
    let E := r102BackboneEdges β k u u l
    have hu : u ∈ r102GridPinSet k := r102_sort_grid_mem k (by rw [hs]; exact List.mem_cons_self)
    have hl : ∀ b ∈ l, b ∈ r102GridPinSet k := fun b hm => r102_sort_grid_mem k
      (by rw [hs]; exact List.mem_cons_of_mem u hm)
    have ho : (u::l).Pairwise (· < ·) := by rw [← hs]; exact r102_sorted_grid_strict k
    have hp := r102_backbone_duration_pos hb k hu hu hl ho
    have pl := r102_actual_ising_coupling_nonneg hg hL E hp
    have pj := r102_actual_ising_coupling_nonneg hg hJ E hp
    have h := currentMoment_mono (r102IsingLeft E) (r102IsingRight E) pl
      (r102_ising_coupling_mono (Γ:=Γ) hLJ E) (pairSource i j)
    change r102MeshCov Γ β L k (x,z) ≤ r102MeshCov Γ β J k (x,z)
    rw [r102_actual_ising_zero_bias hg hb L k hs hi hj,r102_actual_ising_zero_bias hg hb J k hs hi hj]
    exact ((r102_weighted_zero_eq_current (r102IsingLeft E) (r102IsingRight E) pl i j).trans_le h).trans_eq
      (r102_weighted_zero_eq_current (r102IsingLeft E) (r102IsingRight E) pj i j).symm
  have one : (1:ℝ) ∈ Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  by_cases x0 : x=0
  · subst x
    simp only [r102_ring_cov_wrap_left hg.le hb]
    by_cases z0 : z=0
    · subst z
      simp only [r102_ring_cov_wrap_right hg.le hb]
      exact m one one
    · exact m one ⟨lt_of_le_of_ne hz.1 (Ne.symm z0),hz.2⟩
  · have hx' : x ∈ Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm x0),hx.2⟩
    by_cases z0 : z=0
    · subst z
      simp only [r102_ring_cov_wrap_right hg.le hb]
      exact m hx' one
    · exact m hx' ⟨lt_of_le_of_ne hz.1 (Ne.symm z0),hz.2⟩

theorem r102_ring_cov_abs_le_one (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (y : ℝ × ℝ) :
    |r102RingCov Γ β K y| ≤ 1 := by
  have := free_prob hg hb 1
  exact expo_bound (local_tilt_tame β K 1)
    ⟨Measurable.of_uncurry_right (f:=fun p y => crossQ β p p y) (y:=y) (cross_joint 1 β),
      1,fun p => cross_cap β p p y⟩ (fun p => cross_cap β p p y)

def r102ExactCovKernel (Γ β : ℝ) (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) : Kern :=
  let p : MemLp (r102RingCov Γ β K) 2 clock2 :=
    MemLp.of_bound (r102_ring_cov_meas hg hb K).aestronglyMeasurable 1
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact r102_ring_cov_abs_le_one hg hb K y)
  p.toLp _

theorem r102_exact_cov_kernel_ae (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) :
    r102ExactCovKernel Γ β hg hb K =ᵐ[clock2] r102RingCov Γ β K := by
  unfold r102ExactCovKernel
  exact MemLp.coeFn_toLp _

theorem r102_exact_cov_kernel_mono (hg : 0 < Γ) (hb : 0 < β)
    (hL : ∀ᵐ u ∂clock2, 0 ≤ L u) (hLJ : ∀ᵐ u ∂clock2, L u ≤ J u) :
    ∀ᵐ u ∂clock2, r102ExactCovKernel Γ β hg.le hb L u ≤ r102ExactCovKernel Γ β hg.le hb J u := by
  filter_upwards [ae_clock,r102_exact_cov_kernel_ae hg.le hb L,r102_exact_cov_kernel_ae hg.le hb J]
    with u hu el ej
  change r102ExactCovKernel Γ β hg.le hb L u = r102RingCov Γ β L u at el
  change r102ExactCovKernel Γ β hg.le hb J u = r102RingCov Γ β J u at ej
  rw [el,ej]
  exact r102_ring_cov_monotone hg hb hL hLJ hu.1 hu.2

theorem r102_exact_cov_kernel_unit (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) :
    ‖r102ExactCovKernel Γ β hg hb K‖ ≤ 1 := by
  have ae : ∀ᵐ y ∂clock2, ‖r102ExactCovKernel Γ β hg hb K y‖ ≤ 1 := by
    filter_upwards [r102_exact_cov_kernel_ae hg hb K] with y hy
    rw [hy,Real.norm_eq_abs]
    exact r102_ring_cov_abs_le_one hg hb K y
  have r := Lp.norm_le_of_ae_bound (by norm_num : (0:ℝ)≤1) ae
  have h : measureUnivNNReal clock2 = 1 := by simp [measureUnivNNReal]
  simpa only [h,NNReal.coe_one,Real.one_rpow,mul_one] using r

end SK
end
end
#print axioms SK.r102_ring_cov_monotone
#print axioms SK.r102_ring_cov_abs_le_one
#print axioms SK.r102_exact_cov_kernel_ae
#print axioms SK.r102_exact_cov_kernel_mono
#print axioms SK.r102_exact_cov_kernel_unit
