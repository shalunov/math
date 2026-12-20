module
public import SKBaseCanonicalDual
public import SKCanonicalStationaryPressureLower

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK
open SKPressureContact

/-- The literal marked-ring covariance represented as an L² kernel
    gives the physical probe pairing at the original one-site law.
    This is a fixed-temperature linear Fubini identity. -/
theorem actual_ringFixed_of_covariance_ae {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (X C : Kern) (h : C =ᵐ[clock2] r102RingCov Γ β X) :
    ringFixed Γ β X C := by
  have := free_prob hg hb 1
  intro J
  let μ := freeLoops 1 Γ β
  let V := localMark (n:=1) β X
  let ν := reweight μ V
  have hV : Tame V := local_tilt_tame β X 1
  have : IsProbabilityMeasure ν := reweight_prob μ hV
  let f (w : History 1×(ℝ×ℝ)) := J w.2 * crossQ β w.1 w.1 w.2
  have hm : Measurable f :=
    ((Lp.stronglyMeasurable J).measurable.comp measurable_snd).mul (cross_joint 1 β)
  have iJ : Integrable (fun u=>J u) clock2 := (Lp.memLp J).integrable (by norm_num)
  have ib : Integrable (fun w : History 1×(ℝ×ℝ)=>|J w.2|) (ν.prod clock2) := by
    simpa only [one_mul] using (integrable_const (1:ℝ) (μ:=ν)).mul_prod iJ.abs
  have i : Integrable f (ν.prod clock2) := by
    refine ib.mono' hm.aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs,show f w=J w.2*crossQ β w.1 w.1 w.2 from rfl,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (cross_cap ..)
  have a (p : History 1) : localMark β J p=∫ u,f (p,u) ∂clock2 := by
    rw [localMark,Nat.cast_one,one_mul,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(cross_mem β p p).coeFn_toLp] with u hu
    change ((cross_mem β p p).toLp _) u = crossQ β p p u at hu
    change inner ℝ (J u) ((cross_mem β p p).toLp _ u)=_
    rw [hu]
    simp [f,mul_comm]
  have b (u : ℝ×ℝ) : (∫ p,f (p,u) ∂ν)=J u*r102RingCov Γ β X u := by
    change (∫ p,J u*crossQ β p p u ∂ν)=_
    rw [integral_const_mul,reweight_int hV]
    rfl
  change expoE μ V (localMark (n:=1) β J)=inner ℝ J C
  have hExpo : expoE μ V (localMark (n:=1) β J) =
      ∫ p,localMark (n:=1) β J p ∂ν := (reweight_int hV (localMark (n:=1) β J)).symm
  rw [hExpo]
  simp_rw [a]
  have fuv : Integrable (Function.uncurry (fun p u=>f (p,u))) (ν.prod clock2) := i
  rw [integral_integral_swap fuv]
  simp_rw [b]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with u hu
  rw [hu]
  simp [mul_comm]

theorem actual_canonical_map_fixed_probe {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (t : ℝ) (C : Kern) (h : r102CanonicalRingMap Γ β t hg hb C=C) :
    ringFixed Γ β (ringField β t C) C := by
  have e := r102_canonical_map_ae hg hb t C
  rw [h] at e
  exact actual_ringFixed_of_covariance_ae hg hb _ _ e

/-- A genuine strict canonical ring fixed point is in the effective
    dual domain and has its true physical conjugate value. It is not
    thereby asserted to maximize the unmarked physical pressure. -/
theorem actual_strict_canonical_dual_from_physical_rows {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β) (C : Kern)
    (hc : ∀ᵐ u ∂clock2,0≤ringField β 1 C u)
    (hfix : r102CanonicalRingMap Γ β 1 hg.le hb C=C)
    {d : ℝ} (hd : 0≤d) (hs : β*d<1)
    (hr : ∀ᵐ x ∂clock,(∫ y,r102RingCov Γ β (ringField β 1 C) (x,y) ∂clock)≤d)
    (hk : ∀ᵐ y ∂clock,(∫ x,r102RingCov Γ β (ringField β 1 C) (x,y) ∂clock)≤d) :
    IsGreatest (dualValues (physicalF Γ β) C)
      (inner ℝ (ringField β 1 C) C-ringFree Γ β (ringField β 1 C)) :=
  actual_ring_touch_dual_attainment hg.le hb
    (ProjectedOverlap.actual_corrected_strict_ferromagnetic hg hb _ hc hd hs hr hk)
    (actual_canonical_map_fixed_probe hg.le hb 1 C hfix)

end SK
end
end
#print axioms SK.actual_ringFixed_of_covariance_ae
#print axioms SK.actual_canonical_map_fixed_probe
#print axioms SK.actual_strict_canonical_dual_from_physical_rows
