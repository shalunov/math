module

public import SKR102ClockIntervalRows
public import SKR102OriginalFoldedProbeSeparation

@[expose] public section


noncomputable section
open MeasureTheory Filter Set AddCircle Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK

local instance r102CirclePositiveEven : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem r102_thermal_joint_cont (β : ℝ) :
    Continuous (fun z : ℝ×ℝ=>thermal β z.2 z.1) := by
  unfold thermal
  have hn : Continuous (fun z : ℝ×ℝ=>Real.exp (-z.2*z.1)+Real.exp (-(β-z.2)*z.1)) := by
    fun_prop
  have hd : Continuous (fun z : ℝ×ℝ=>1+Real.exp (-β*z.1)) := by
    fun_prop
  exact hn.div hd (fun _=>by positivity)

private theorem r102_probe_scales_to_unit (β w v : ℝ) :
    thermal β (β*v) w = thermal 1 v (β*w) := by
  unfold thermal
  congr 3 <;> ring

private theorem r102_circle_folds_at_half (β w : ℝ) {v : ℝ}
    (hv : v∈Icc (0:ℝ) (1/2)) :
    r102CircleFolded β w (v:R102UnitCircle)=thermal 1 v (β*w) := by
  unfold r102CircleFolded
  rw [(AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num)).mpr
    (by rw [abs_of_nonneg hv.1,abs_one]; exact hv.2),abs_of_nonneg hv.1,r102_probe_scales_to_unit]

private theorem r102_circle_centered_integral (F : R102UnitCircle→ℝ) :
    (∫ v,F v ∂haarAddCircle) = ∫ x in (-1/2:ℝ)..(1/2:ℝ),F (x:R102UnitCircle) := by
  rw [integral_haarAddCircle,inv_one,one_smul,←AddCircle.intervalIntegral_preimage
    (T:=(1:ℝ)) (-1/2:ℝ) F]
  norm_num

private theorem r102_evendiff_test_on_half
    {β w : ℝ} (D : C(R102UnitCircle,ℝ))
    (h : ∫ v,D v*r102CircleFolded β w v ∂haarAddCircle=0) :
    (∫ r in Icc (0:ℝ) (1/2),
      (D (r:R102UnitCircle)+D (-(r:R102UnitCircle)))*thermal 1 r (β*w))=0 := by
  let f := fun r : ℝ=>D (r:R102UnitCircle)*r102CircleFolded β w (r:R102UnitCircle)
  have fcont : Continuous f := (D.continuous.mul (r102_circle_folded_cont β w)).comp
    (AddCircle.continuous_mk' (1:ℝ))
  have eq : (∫ r in (0:ℝ)..(1/2:ℝ), f r+f (-r)) = 0 := by
    have fi : IntervalIntegrable (fun r=>f (-r)) volume (0:ℝ) (1/2) :=
      (fcont.comp continuous_neg).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (fcont.intervalIntegrable _ _) fi,intervalIntegral.integral_comp_neg]
    norm_num only [neg_zero]
    rw [add_comm,intervalIntegral.integral_add_adjacent_intervals (fcont.intervalIntegrable _ _)
      (fcont.intervalIntegrable _ _)]
    have z := (r102_circle_centered_integral (fun v=>D v*r102CircleFolded β w v)).symm.trans h
    simpa only [neg_div, f] using z
  rw [intervalIntegral.integral_of_le (by norm_num),setIntegral_congr_set Ioc_ae_eq_Icc] at eq
  refine Eq.trans ?_ eq
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr
  change _ = f r + f (-r)
  simp only [f,AddCircle.coe_neg,r102_circle_folded_neg,r102_circle_folds_at_half β w hr]
  ring

private def r102HalfUnitMeasure : Measure (R102HalfLag 1) :=
  (volume : Measure ℝ).comap Subtype.val

private instance r102HalfUnitFinite : IsFiniteMeasure r102HalfUnitMeasure := by
  constructor
  rw [r102HalfUnitMeasure,comap_subtype_coe_apply measurableSet_Icc,Set.image_univ,Subtype.range_coe,
    Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private instance r102HalfUnitCompact : CompactSpace (R102HalfLag 1) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

private def r102_half_pairing_CLM (E : C(R102HalfLag 1,ℝ)) : C(R102HalfLag 1,ℝ) →L[ℝ] ℝ := by
  let μ := r102HalfUnitMeasure
  have hI (v : C(R102HalfLag 1,ℝ)) : Integrable (fun t=>E t*v t) μ :=
    (E.continuous.mul v.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(R102HalfLag 1,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v=>∫ t,E t*v t ∂μ
      map_add' := fun u v=>by
        change (∫ t,E t*(u t+v t) ∂μ)=(∫ t,E t*u t ∂μ)+(∫ t,E t*v t ∂μ)
        simp_rw [mul_add,integral_add (hI u) (hI v)]
      map_smul' := fun c v=>by
        change (∫ t,E t*(c*v t) ∂μ)=c*(∫ t,E t*v t ∂μ)
        rw [←integral_const_mul]
        exact integral_congr_ae (ae_of_all _ (fun t=>by ring)) }
  refine L.mkContinuous (‖E‖*μ.real univ) (fun g=>?_ )
  change ‖∫ t,E t*g t ∂μ‖ ≤ ‖E‖*μ.real univ*‖g‖
  have n := norm_integral_le_of_norm_le (f:=fun t=>E t*g t)
    (integrable_const (μ:=μ) (‖E‖*‖g‖)) (ae_of_all μ (fun t=>by
      rw [norm_mul]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (ContinuousMap.norm_coe_le_norm _ _)
        (norm_nonneg _) (norm_nonneg _)))
  rw [integral_const,smul_eq_mul] at n
  exact n.trans_eq (by ring)

private theorem r102_half_pairing_eval (E G : C(R102HalfLag 1,ℝ)) :
    r102_half_pairing_CLM E G = ∫ t,E t*G t ∂r102HalfUnitMeasure := rfl

private theorem r102_half_pairing_dense_forces_sq
    (E : C(R102HalfLag 1,ℝ))
    (h : ∀ w : ℝ, (∫ t,E t*r102HalfFoldedMode 1 w t ∂r102HalfUnitMeasure)=0) :
    (∫ t,E t*E t ∂r102HalfUnitMeasure)=0 := by
  let Φ := r102_half_pairing_CLM E
  have hs : Submodule.span ℝ (range (r102HalfFoldedMode 1)) ≤ Φ.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    exact h w
  have hz : closure (Submodule.span ℝ (range (r102HalfFoldedMode 1)) : Set C(R102HalfLag 1,ℝ))
      ⊆ {g | Φ g=0} :=
    closure_minimal (fun g hg=>hs hg) (isClosed_eq Φ.continuous continuous_const)
  rw [(r102_half_folded_test_span_dense 1).closure_eq] at hz
  exact hz (mem_univ E)

private theorem r102_half_even_diff_cont (D : C(R102UnitCircle,ℝ)) :
    Continuous (fun r : ℝ=>D (r:R102UnitCircle)+D (-(r:R102UnitCircle))) := by
  have d := (AddCircle.continuous_mk' (1:ℝ))
  exact (D.continuous.comp d).add (D.continuous.comp d.neg)

theorem r102_oscillator_weighted_rows_force_even_diff
    {β : ℝ} (hb : 0<β) (D : C(R102UnitCircle,ℝ))
    (h : ∀ w>0, (∫ v,D v*r102CircleFolded β w v ∂haarAddCircle)=0) :
    ∀ v∈Icc (0:ℝ) (1/2),D (v:R102UnitCircle)+D (-(v:R102UnitCircle))=0 := by
  let d := fun v : ℝ=>D (v:R102UnitCircle)+D (-(v:R102UnitCircle))
  have dc : Continuous d := r102_half_even_diff_cont D
  let E : C(R102HalfLag 1,ℝ) :=
    ⟨fun t=>d t.val,dc.comp continuous_subtype_val⟩
  let j := fun w : ℝ=>∫ r in Icc (0:ℝ) (1/2), d r*thermal 1 r w
  have jpos (w : ℝ) (hw : 0<w) : j w=0 := by
    have z := r102_evendiff_test_on_half D (h (w/β) (div_pos hw hb))
    rwa [show β*(w/β)=w by field_simp] at z
  have jc : Continuous j := by
    apply continuous_parametric_integral_of_continuous _ isCompact_Icc
    exact (dc.comp continuous_snd).mul (r102_thermal_joint_cont 1)
  have jzero : j 0=0 := by
    have hsub : Ioi (0:ℝ) ⊆ {w | j w=0} := jpos
    have hcl := closure_minimal hsub (isClosed_eq jc continuous_const)
    rw [closure_Ioi] at hcl
    exact hcl (le_refl (0:ℝ))
  have jp (w : ℝ) (hw : 0≤w) : (∫ t,E t*r102HalfFoldedMode 1 w t ∂r102HalfUnitMeasure)=0 := by
    have hhere : j w=0 := by
      rcases hw.eq_or_lt with hw|hw
      · rwa [←hw]
      · exact jpos w hw
    simp_rw [r102_half_folded_mode_matches_thermal]
    change (∫ t : R102HalfLag 1,d t.val*thermal 1 t.val w ∂r102HalfUnitMeasure)=0
    exact (integral_subtype_comap (μ:=(volume : Measure ℝ))
      (s:=Icc (0:ℝ) (1/2)) measurableSet_Icc (fun r=>d r*thermal 1 r w)).trans hhere
  have ja (w : ℝ) : (∫ t,E t*r102HalfFoldedMode 1 w t ∂r102HalfUnitMeasure)=0 := by
    rcases le_total 0 w with hw|hw
    · exact jp w hw
    · have eq : r102HalfFoldedMode 1 w=r102HalfFoldedMode 1 (-w) := by
        ext t
        simp [r102HalfFoldedMode,r102CenteredCoshMode,neg_mul,neg_div]
      rw [eq]
      exact jp (-w) (neg_nonneg.mpr hw)
  have sq := r102_half_pairing_dense_forces_sq E ja
  change (∫ t : R102HalfLag 1,d t.val*d t.val ∂r102HalfUnitMeasure)=0 at sq
  have en : ∫ t in Icc (0:ℝ) (1/2), d t*d t = 0 :=
    (integral_subtype_comap (μ:=(volume : Measure ℝ))
      (s:=Icc (0:ℝ) (1/2)) measurableSet_Icc (fun r=>d r*d r)).symm.trans sq
  have ed : (fun t=>d t*d t)=ᵐ[volume.restrict (Icc (0:ℝ) (1/2))] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun t=>mul_self_nonneg (d t)))
      ((dc.mul dc).integrableOn_Icc)).mp en
  have dz : d=ᵐ[volume.restrict (Icc (0:ℝ) (1/2))] 0 :=
    ed.mono (fun t ht=>(mul_eq_zero.mp ht).elim id id)
  have hcl : Icc (0:ℝ) (1/2) ⊆ closure (interior (Icc (0:ℝ) (1/2))) := by
    rw [interior_Icc,closure_Ioo (by norm_num : (0:ℝ)≠1/2)]
  exact fun v hv=>Measure.eqOn_of_ae_eq dz dc.continuousOn continuousOn_const hcl hv

#print axioms SK.r102_oscillator_weighted_rows_force_even_diff
end SK

