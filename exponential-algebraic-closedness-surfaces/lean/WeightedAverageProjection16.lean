module
public import WeightedDiscTest16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Real Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
def kernel (z:ℂ):ℝ≥0∞:=ENNReal.ofReal ‖z‖⁻¹
theorem kernel_measurable:Measurable kernel:=by unfold kernel;fun_prop
theorem bounded_kernel (r:ℝ):
    (∫⁻z in ball (0:ℂ) r,kernel z)<⊤:=by
  let f:ℂ→ℝ≥0∞:=(ball 0 r).indicator kernel
  rw [←lintegral_indicator measurableSet_ball]
  change (∫⁻z,f z)<⊤
  rw [←Complex.lintegral_comp_polarCoord_symm]
  let K:=Icc (0:ℝ) (max 0 r) ×ˢ Icc (-Real.pi) Real.pi
  have kc:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have cmp:(∫⁻p in Complex.polarCoord.target, ENNReal.ofReal p.1 • f (Complex.polarCoord.symm p))≤
      ∫⁻p in Complex.polarCoord.target,K.indicator (fun _=>1) p:=by
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict Complex.polarCoord.open_target.measurableSet] with p hp
    have ht:p∈Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi:=hp
    have norm:‖Complex.polarCoord.symm p‖=p.1:=by simp [polar_ray,norm_smul,norm_ray,Real.norm_eq_abs,abs_of_pos ht.1]
    by_cases mem:Complex.polarCoord.symm p∈ball (0:ℂ) r
    · have pr:p.1<r:=by simpa only [mem_ball,dist_zero_right,norm] using mem
      have member:p∈K:=⟨⟨ht.1.le,pr.le.trans (le_max_right ..)⟩,⟨ht.2.1.le,ht.2.2.le⟩⟩
      simp only [f,indicator_of_mem mem,kernel,norm,smul_eq_mul,←ENNReal.ofReal_mul ht.1.le,mul_inv_cancel₀ ht.1.ne',ENNReal.ofReal_one,indicator_of_mem member,le_refl]
    · simp only [f,indicator_of_notMem mem,smul_zero,zero_le]
  apply lt_of_le_of_lt cmp
  apply lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
  rw [lintegral_indicator kc.measurableSet,lintegral_const,Measure.restrict_apply_univ,one_mul]
  exact kc.measure_lt_top
def kernelBudget:ℝ≥0∞:=(∫⁻z in ball (0:ℂ) 4,kernel z)+volume (ball (0:ℂ) 1)
theorem kernelBudget_lt:kernelBudget<⊤:=ENNReal.add_lt_top.mpr ⟨bounded_kernel _,measure_ball_lt_top⟩
/-- Uniform polar-parameter average, valid even when the complex line is almost
tangent. The denominator vanishes at one harmless parameter only. -/
theorem affine_kernel (a b:ℂ)(nz:(a,b)≠0):
    ENNReal.ofReal (max ‖a‖ ‖b‖)*(∫⁻l in ball (0:ℂ) 1,kernel (a+l*b))≤2*kernelBudget:=by
  by_cases far:2*‖b‖<‖a‖
  · have an:0<‖a‖:=by linarith [norm_nonneg b]
    rw [max_eq_left (by linarith [norm_nonneg b])]
    rw [←lintegral_const_mul' _ _ (by simp)]
    calc
      _≤∫⁻_l in ball (0:ℂ) 1,(2:ℝ≥0∞):=by
        apply lintegral_mono_ae;filter_upwards [self_mem_ae_restrict measurableSet_ball] with l hl
        have ln:‖l‖<1:=by simpa [mem_ball] using hl
        have low:‖a‖≤2*‖a+l*b‖:=by
          have q:=norm_sub_norm_le a (-(l*b))
          rw [norm_neg,sub_neg_eq_add,norm_mul] at q
          nlinarith [mul_le_mul_of_nonneg_right ln.le (norm_nonneg b)]
        have dn:0<‖a+l*b‖:=by linarith
        rw [kernel,←ENNReal.ofReal_mul (norm_nonneg _)]
        exact_mod_cast (show ENNReal.ofReal (‖a‖*‖a+l*b‖⁻¹)≤ENNReal.ofReal 2 from ENNReal.ofReal_le_ofReal (by rw [←div_eq_mul_inv];exact (div_le_iff₀ dn).mpr low))
      _≤_:=by simp only [lintegral_const,Measure.restrict_apply_univ];exact mul_le_mul_right (le_add_left (le_refl _)) 2
  · have le:‖a‖≤2*‖b‖:=le_of_not_gt far
    have bn:b≠0:=by intro bz;subst b;simp at le;exact nz (Prod.ext le rfl)
    let c:=a/b
    have cb:‖c‖≤2:=by rw [show ‖c‖=‖a‖/‖b‖ from norm_div ..];exact (div_le_iff₀ (norm_pos_iff.mpr bn)).mpr le
    have piece(l:ℂ):ENNReal.ofReal (max ‖a‖ ‖b‖)*kernel (a+l*b) ≤2*kernel (l+c):=by
      have eq:a+l*b=(l+c)*b:=by dsimp [c];field_simp;ring
      have ratio:max ‖a‖ ‖b‖/‖b‖≤2:=(div_le_iff₀ (norm_pos_iff.mpr bn)).mpr (max_le le (by linarith [norm_nonneg b]))
      simp only [eq,kernel,norm_mul,mul_inv_rev]
      rw [←ENNReal.ofReal_mul (le_max_of_le_right (norm_nonneg b)),←mul_assoc]
      change ENNReal.ofReal ((max ‖a‖ ‖b‖*‖b‖⁻¹)*‖l+c‖⁻¹)≤_
      rw [ENNReal.ofReal_mul (mul_nonneg (le_max_of_le_right (norm_nonneg b)) (inv_nonneg.mpr (norm_nonneg b)))]
      exact mul_le_mul_left (by simpa [div_eq_mul_inv] using ENNReal.ofReal_le_ofReal ratio) _
    rw [←lintegral_const_mul' _ _ (by simp)]
    apply (lintegral_mono piece).trans
    rw [lintegral_const_mul' _ _ (by simp)]
    apply mul_le_mul_right
    let k':=(ball (0:ℂ) 4).indicator kernel
    have eq:(∫⁻l in ball (0:ℂ) 1,kernel (l+c))=∫⁻l in ball (0:ℂ) 1,k' (l+c):=by
      apply setLIntegral_congr_fun measurableSet_ball;intro l hl
      have ln:‖l‖<1:=by simpa [mem_ball] using hl
      exact (indicator_of_mem (show l+c∈ball (0:ℂ) 4 by rw [mem_ball,dist_zero_right];linarith [norm_add_le l c]) _).symm
    rw [eq]
    apply (setLIntegral_le_lintegral _ _).trans
    rw [lintegral_add_right_eq_self];change (∫⁻x,(ball (0:ℂ) 4).indicator kernel x)≤_
    rw [lintegral_indicator measurableSet_ball];exact le_add_right (le_refl _)
end EAC.ResultI.Weighted15.Divisor16
end
