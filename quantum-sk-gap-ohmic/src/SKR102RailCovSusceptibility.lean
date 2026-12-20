module
public import SKR102RailMGFQuadratic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro Set Finset ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {Γ β : ℝ}

theorem r102_actual_ring_cov_cap (hg : 0≤Γ) (hb : 0<β) (K : Kern) (z : ℝ×ℝ) :
    |r102RingCov Γ β K z|≤1 := by
  have := free_prob hg hb 1
  unfold r102RingCov
  apply expo_bound (local_tilt_tame β K 1) _
    (fun p=>cross_cap β p p z)
  exact ⟨Measurable.of_uncurry_right (f:=fun p z=>crossQ β p p z)
    (y:=z) (cross_joint 1 β),1,fun p=>cross_cap β p p z⟩

/-- Positive covariance operator Schur bound on the actual unit
probability clock; no pointwise grid row estimate is required. -/
theorem r102_ring_cov_schur (hg : 0≤Γ) (hb : 0<β) (K : Kern) (f : ClockVector) {d : ℝ}
    (hp : ∀ᵐ z ∂clock2,0≤r102RingCov Γ β K z)
    (hr : ∀ᵐ x ∂clock,(∫ y,r102RingCov Γ β K (x,y) ∂clock)≤d)
    (hc : ∀ᵐ y ∂clock,(∫ x,r102RingCov Γ β K (x,y) ∂clock)≤d) :
    (∫ z,r102AbsRailPair f z*r102RingCov Γ β K z ∂clock2) ≤ d*‖f‖^2 := by
  let C := r102RingCov Γ β K
  let u (x : ℝ) := f x^2
  have hu : Integrable u clock := (memLp_two_iff_integrable_sq (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  have hd : Measurable C := r102_ring_cov_meas hg hb K
  have hfm : Measurable (fun x=>f x) := (Lp.stronglyMeasurable f).measurable
  have hup : Measurable u := hfm.pow_const 2
  have r (z : ℝ×ℝ) : |C z|≤1 := r102_actual_ring_cov_cap hg hb K z
  have i₁ : Integrable (fun z=>u z.1*C z) clock2 := by
    have i : Integrable (fun z : ℝ×ℝ=>u z.1) clock2 := by
      simpa only [mul_one] using hu.mul_prod (integrable_const (1:ℝ) (μ:=clock))
    refine i.abs.mono' ((hup.comp measurable_fst).mul hd).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (r z)
  have i₂ : Integrable (fun z=>u z.2*C z) clock2 := by
    have i : Integrable (fun z : ℝ×ℝ=>u z.2) clock2 := by
      simpa only [one_mul] using (integrable_const (1:ℝ) (μ:=clock)).mul_prod hu
    refine i.abs.mono' ((hup.comp measurable_snd).mul hd).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (r z)
  have ii : Integrable (fun z=>r102AbsRailPair f z*C z) clock2 := by
    have i : Integrable (r102AbsRailPair f) clock2 :=
      ((Lp.memLp f).integrable (by norm_num)).abs.mul_prod ((Lp.memLp f).integrable (by norm_num)).abs
    have m : Measurable (r102AbsRailPair f) :=
      (((hfm.comp measurable_fst).abs).mul ((hfm.comp measurable_snd).abs))
    refine i.abs.mono' (m.mul hd).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (r z)
  have h1 : (∫ z,u z.1*C z ∂clock2) ≤ d*(∫ x,u x ∂clock) := by
    rw [integral_prod _ i₁,← integral_const_mul]
    apply integral_mono_ae i₁.integral_prod_left (hu.const_mul _)
    filter_upwards [hr] with x hx
    change (∫ y,u x*C (x,y) ∂clock)≤d*u x
    rw [integral_const_mul,mul_comm d]
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have h2 : (∫ z,u z.2*C z ∂clock2) ≤ d*(∫ y,u y ∂clock) := by
    rw [integral_prod_symm _ i₂,← integral_const_mul]
    apply integral_mono_ae i₂.integral_prod_right (hu.const_mul _)
    filter_upwards [hc] with y hy
    change (∫ x,u y*C (x,y) ∂clock)≤d*u y
    rw [integral_const_mul,mul_comm d]
    exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
  have hi := integral_mono_ae ii ((i₁.add i₂).div_const 2) (by
    filter_upwards [hp] with z hz
    have q : r102AbsRailPair f z ≤ (u z.1+u z.2)/2 := by
      unfold u r102AbsRailPair
      nlinarith only [sq_nonneg (|f z.1|-|f z.2|),sq_abs (f z.1),sq_abs (f z.2)]
    change r102AbsRailPair f z*C z ≤ (u z.1*C z+u z.2*C z)/2
    have e := mul_le_mul_of_nonneg_right q hz
    linarith only [e])
  change (∫ z,r102AbsRailPair f z*C z ∂clock2)≤
    ∫ z,(u z.1*C z+u z.2*C z)/2 ∂clock2 at hi
  rw [integral_div,integral_add i₁ i₂] at hi
  have hnorm : (∫ x,u x ∂clock)=‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards with x
    simp [u,pow_two]
  rw [hnorm] at h1 h2
  linarith only [hi,h1,h2]

/-- End-to-end continuum actual corrected-pressure consequence of the
finite Ising signed-MGF estimate and strict actual marked
susceptibility. β is fixed before the mesh/thermodynamic limits. -/
theorem r102_corrected_eq_ring_from_finite_MGF (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    {d : ℝ} (hd : 0≤d) (hs : β*d<1)
    (hp : ∀ᵐ z ∂clock2,0≤r102RingCov Γ β K z)
    (hr : ∀ᵐ x ∂clock,(∫ y,r102RingCov Γ β K (x,y) ∂clock)≤d)
    (hc : ∀ᵐ y ∂clock,(∫ x,r102RingCov Γ β K (x,y) ∂clock)≤d)
    (hgrid : ∀ k ij,0≤r102GridCov Γ β K k ij)
    (hm : ∀ (f : ClockVector) k,r102MeshRailMGF Γ β K f k ≤
      Real.exp ((∑ ij,|r102GridRailTest f k ij.1| * |r102GridRailTest f k ij.2| *
        r102GridCov Γ β K k ij)/2)) :
    physicalF Γ β K=ringFree Γ β K := by
  refine physical_corrected_eq_ring_of_MGF hg hb K hd hs (fun f=>?_ )
  refine (r102_signed_MGF_from_grid_cov hg hb K f hgrid (hm f)).trans (Real.exp_le_exp.mpr ?_)
  have e := r102_ring_cov_schur hg hb K f hp hr hc
  linarith only [e]

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.r102_ring_cov_schur
#print axioms SK.ProjectedOverlap.r102_corrected_eq_ring_from_finite_MGF
