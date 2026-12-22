module
public import OrdinaryWallSlices16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
variable {d:ℕ}
/-- A shrinking hyperplane layer produces no residual distribution if its
coefficient vanishes on almost every normal slice. Constants may depend on
the fixed compact test, never on the layer thickness. -/
theorem layer_vanish (f:Cut (d+1))(i:Fin (d+1))(tr:f (axis i)≠0)
    (ε:ℕ→ℝ)(pos:∀k,0<ε k)(χ:ℝ→ℝ)(cc:Continuous χ)
    (g:ℕ→WeightCone (d+1)→ℝ)(gc:∀k,Continuous (g k))
    (A B R T:ℝ)(ca:∀s,|χ s|≤A)(ga:∀k z,|g k z|≤B)
    (ct:∀s,T < |s|→χ s=0)(gs:∀k z,R<‖z‖→g k z=0)
    (van:∀ᵐy:WeightCone d,∀s:ℝ,Tendsto (fun k=>g k (wallLift f i y (ε k*s))) atTop (𝓝 0)):
    Tendsto (fun k=>∫x:WeightCone (d+1),(ε k)⁻¹*χ (f x/ε k)*g k x) atTop (𝓝 0):=by
  let K:=closedBall (0:WeightCone d) R ×ˢ Icc (-T) T
  have kc:IsCompact K:=(isCompact_closedBall _ _).prod isCompact_Icc
  let G:=fun (k:ℕ)(p:WeightCone d×ℝ)=>χ p.2*g k (wallLift f i p.1 (ε k*p.2))
  have cG (k):Continuous (G k):=by
    apply (cc.comp continuous_snd).mul;apply (gc k).comp
    exact (wallLift_cont f i).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  have no (k)(p:WeightCone d×ℝ)(out:p∉K):G k p=0:=by
    by_cases ht:|p.2|≤T
    · have far:R<‖p.1‖:=by
        by_contra! h;exact out ⟨by simpa using h,abs_le.mp ht⟩
      have le:‖p.1‖≤‖wallLift f i p.1 (ε k*p.2)‖:=by
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2;intro j
        simpa [wallLift] using norm_le_pi_norm (wallLift f i p.1 (ε k*p.2)) (i.succAbove j)
      simp [G,gs k _ (far.trans_le le)]
    simp [G,ct _ (lt_of_not_ge ht)]
  let μ:Measure (WeightCone d×ℝ):=volume.prod volume
  let D:=K.indicator (fun _=>A*B)
  have maj (k p):‖G k p‖≤D p:=by
    by_cases yes:p∈K
    · rw [show D p=A*B from indicator_of_mem yes _];simp only [G,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (ca _) (ga _ _) (abs_nonneg _) ((abs_nonneg (χ 0)).trans (ca 0))
    simp [no k p yes,D,yes]
  have v:∀ᵐp ∂μ,Tendsto (fun k=>G k p) atTop (𝓝 0):=by
    have h:∀ᵐp ∂μ,∀s:ℝ,Tendsto (fun k=>g k (wallLift f i p.1 (ε k*s))) atTop (𝓝 0):=
      (Measure.quasiMeasurePreserving_fst (μ:=volume) (ν:=(volume:Measure ℝ))).ae van
    filter_upwards [h] with p hp;simpa [G] using (hp p.2).const_mul (χ p.2)
  have id:Integrable D μ:=(integrable_indicator_iff kc.isClosed.measurableSet).mpr (integrableOn_const kc.measure_ne_top)
  have small:=tendsto_integral_of_dominated_convergence D (fun k=>(cG k).aestronglyMeasurable) id (fun k=>ae_of_all _ (maj k)) v
  have read (k):(∫x:WeightCone (d+1),(ε k)⁻¹*χ (f x/ε k)*g k x)=|(f (axis i))⁻¹| *(∫p,G k p ∂μ):=by
    have cs:HasCompactSupport (g k):=HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx=>by
      by_contra out;apply hx;apply gs;simpa using out
    rw [layer_coordinates f i tr _ (pos k) χ (g k) (by
      apply Continuous.integrable_of_hasCompactSupport _ cs.mul_left
      exact (continuous_const.mul (cc.comp (f.continuous_of_finiteDimensional.div_const _))).mul (gc k))]
    rw [integral_prod (G k) ((id.mono' (cG k).aestronglyMeasurable (ae_of_all _ (maj k))))]
  simpa only [read,integral_zero,mul_zero] using
    (show Tendsto (fun k=>|(f (axis i))⁻¹| *(∫p,G k p ∂μ)) atTop (𝓝 (|(f (axis i))⁻¹| *(∫_p:WeightCone d×ℝ,(0:ℝ) ∂μ))) from small.const_mul _)
end EAC.ResultI.StrictCone.Newton16
end
