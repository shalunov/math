module
public import WeightedDivisorWeak16
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set Metric Real
namespace EAC.ResultI.Weighted15.Divisor16
def ray (θ:ℝ):ℂ:=Complex.exp (θ*Complex.I)
theorem norm_ray (θ:ℝ):‖ray θ‖=1:=by simp [ray,Complex.norm_exp]
theorem ray_continuous:Continuous ray:=by unfold ray;fun_prop
theorem polar_ray (p:ℝ×ℝ): Complex.polarCoord.symm p=p.1 • ray p.2:=by
  simp only [Complex.polarCoord_symm_apply,ray,Complex.exp_mul_I,Complex.real_smul,Complex.ofReal_cos,Complex.ofReal_sin]
def logFlux (χ:ℂ→ℝ)(z:ℂ):ℝ:=fderiv ℝ χ z z/‖z‖^2
/-- Distributional flux of a single logarithmic point singularity,
with its exact 2π normalization, for all compact C¹ tests. -/
theorem logarithmic_flux {χ:ℂ→ℝ}(sc:ContDiff ℝ 1 χ)(supp:HasCompactSupport χ):
    (∫z,logFlux χ z) = -(2*π)*χ 0:=by
  obtain ⟨R,hR⟩:= (isBounded_iff_subset_closedBall (0:ℂ)).mp supp.isBounded
  let F:=fun p:ℝ×ℝ=>fderiv ℝ χ (p.1 • ray p.2) (ray p.2)
  have fc:Continuous F:=(sc.continuous_fderiv one_ne_zero |>.comp (continuous_fst.smul (ray_continuous.comp continuous_snd))).clm_apply (ray_continuous.comp continuous_snd)
  have fint:IntegrableOn F ((Ioi (0:ℝ)) ×ˢ Ioo (-π) π) :=by
    apply (fc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc : IsCompact ((Icc 0 R) ×ˢ Icc (-π) π))).of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo)
    rintro ⟨r,θ⟩ ⟨⟨hr,hθ⟩,no⟩
    have gt:R<r:=by by_contra! small;exact no ⟨⟨hr.le,small⟩,⟨hθ.1.le,hθ.2.le⟩⟩
    have out:r • ray θ∉tsupport χ:=by
      intro k;have v:=hR k; simp [mem_closedBall,dist_zero_right,norm_smul,norm_ray,Real.norm_eq_abs,abs_of_pos hr] at v;linarith
    change (fderiv ℝ χ (r • ray θ)) (ray θ)=0
    rw [fderiv_of_notMem_tsupport ℝ out];rfl
  have fibre (θ:ℝ):(∫r in Ioi (0:ℝ),F (r,θ))= -χ 0:=by
    let k:ℝ→ℂ:=fun r=>r • ray θ
    have dk(r):HasDerivAt k (ray θ) r:=by simpa [k] using (hasDerivAt_id r).smul_const (ray θ)
    have cc:ContDiff ℝ 1 k:=by unfold k;fun_prop
    have ss:HasCompactSupport (χ ∘ k):=by
      apply HasCompactSupport.intro (K:=Icc (-|R|) |R|) isCompact_Icc
      intro r nr
      change χ (k r)=0
      apply image_eq_zero_of_notMem_tsupport
      intro inside;have vr:=hR inside
      change dist (r • ray θ) 0≤R at vr
      simp [norm_smul,norm_ray,Real.norm_eq_abs] at vr
      exact nr (abs_le.mp (vr.trans (le_abs_self R)))
    have dd(r):deriv (χ ∘ k) r=F (r,θ):=by
      exact ((sc.differentiable one_ne_zero (k r)).hasFDerivAt.comp_hasDerivAt r (dk r)).deriv
    simp_rw [←dd]
    simpa [k] using ss.integral_Ioi_deriv_eq (sc.comp cc) 0
  rw [← Complex.integral_comp_polarCoord_symm]
  calc
    _=∫p in (Ioi (0:ℝ)) ×ˢ Ioo (-π) π,F p:=by
      apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      rintro ⟨r,θ⟩ ⟨hr,_⟩
      simp only [polar_ray,logFlux,ContinuousLinearMap.map_smul,norm_smul,norm_ray,mul_one,Real.norm_eq_abs,abs_of_pos hr,smul_eq_mul,F]
      have hn:r≠0:=(show 0<r from hr).ne'
      field_simp [hn]
    _=∫θ in Ioo (-π) π, ∫ r in Ioi (0:ℝ),F (r,θ):=by
      change (∫p in _,F p ∂(volume.prod volume))=_
      rw [←setIntegral_prod_swap (Ioi 0) (Ioo (-π) π) F]
      apply setIntegral_prod
      rw [IntegrableOn,←Measure.prod_restrict]
      apply Integrable.swap (f:=F)
      rwa [Measure.prod_restrict]
    _=_:=by simp [fibre,volume_real_Ioo_of_le (show -π≤π by linarith [pi_pos])];ring_nf;simp
end EAC.ResultI.Weighted15.Divisor16
end
