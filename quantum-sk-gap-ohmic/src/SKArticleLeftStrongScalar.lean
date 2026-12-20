module

public import SKArticleLeftStrongGeometry
public import SKClockCone
public import SKArticleLeftAttachedRealization
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory Marked SKCold.Winding
open scoped ENNReal NNReal RealInnerProductSpace
namespace SK
open ScalarCascade

private theorem probe_zero_clockRank (hβ : 0<β) (u v : ClockVector) :
    inner ℝ (clockRank u v) (probeMark hβ 0)=
      (∫ t,u t ∂clock)*(∫ t,v t ∂clock) := by
  rw [L2.inner_def,← integral_prod_mul (μ:=clock) (ν:=clock) (fun t=>u t) (fun t=>v t)]
  apply integral_congr_ae
  filter_upwards [(separated_mem u v).coeFn_toLp,(osc_mem hβ 0).coeFn_toLp] with y hy y0
  simp only [clockRank,probeMark,hy,y0,separableTest,oscillator,abs_zero,thermal_zero,
    Real.inner_apply,mul_one]

theorem positiveClock_tendsto_retained {D : ℕ→Kern} {C : Kern}
    (hD : Tendsto D atTop (𝓝 C)) (hp : ∀ n,positiveClock (D n)) : positiveClock C := by
  have lim (u v : ClockVector) : Tendsto (fun n=>inner ℝ (clockRank u v) (D n)) atTop
      (𝓝 (inner ℝ (clockRank u v) C)) :=
    ((continuous_const.inner continuous_id).tendsto C).comp hD
  exact ⟨fun u v=>tendsto_nhds_unique ((lim u v).congr fun n=>(hp n).1 u v) (lim v u),
    fun u=>ge_of_tendsto (lim u u) (.of_forall fun n=>(hp n).2 u)⟩

theorem positiveClock_lower_original_static {β r q : ℝ} (hb : 0<β) {D : Kern} (hle : q≤r)
    (hp : positiveClock (D-r • probeMark hb 0)) : positiveClock (D-q • probeMark hb 0) := by
  have e : D-q • probeMark hb 0 = (D-r • probeMark hb 0)+(r-q) • probeMark hb 0 := by
    rw [sub_smul]
    abel
  refine ⟨fun u v=>?_,fun u=>?_⟩
  · rw [e,inner_add_right,inner_add_right,hp.1,real_inner_smul_right,real_inner_smul_right,
      probe_zero_clockRank hb,probe_zero_clockRank hb,mul_comm (∫ t,u t ∂clock)]
  · rw [e,inner_add_right,real_inner_smul_right,probe_zero_clockRank hb,← pow_two]
    exact add_nonneg (hp.2 u) (mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg _))

/-- The true limiting support may shrink. We obtain its actual maximum
q ≤ q*, never claim that a top atom survives weak convergence. -/
theorem original_left_compact_top_support {p : ℕ→ProbabilityMeasure (↥Band)}
    {a : ProbabilityMeasure (↥Band)} (hp : Tendsto p atTop (𝓝 a))
    {q : ℕ→↥Band} {r : ↥Band} (hq : Tendsto q atTop (𝓝 r))
    (hs : ∀ n,∀ u∈(p n).toMeasure.support,0≤u.val ∧ u.val≤(q n).val) :
    ∃ z : ↥Band,z∈a.toMeasure.support ∧
      (∀ u∈a.toMeasure.support,0≤u.val ∧ u.val≤z.val) ∧ z.val≤r.val := by
  let L (u : ↥Band) := max 0 (-u.val)
  let U (u : ↥Band) := max 0 (u.val-r.val)
  have lC : Continuous L := by unfold L; fun_prop
  have uC : Continuous U := by unfold U; fun_prop
  have iL : Tendsto (fun n=>∫ u,L u ∂(p n).toMeasure) atTop (𝓝 (∫ u,L u ∂a.toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap (⟨L,lC⟩ : C(↥Band,ℝ))).tendsto a).comp hp
  have iU : Tendsto (fun n=>∫ u,U u ∂(p n).toMeasure) atTop (𝓝 (∫ u,U u ∂a.toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap (⟨U,uC⟩ : C(↥Band,ℝ))).tendsto a).comp hp
  have eL (n : ℕ) : (∫ u,L u ∂(p n).toMeasure)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ:=(p n).toMeasure)] with u hu
    exact max_eq_left (neg_nonpos.mpr (hs n u hu).1)
  have l0 := tendsto_nhds_unique (iL.congr eL) tendsto_const_nhds
  have bU (n : ℕ) : (∫ u,U u ∂(p n).toMeasure)≤|(q n).val-r.val| := by
    have h := integral_mono_ae (compact_int (p n).toMeasure uC)
      (integrable_const (|(q n).val-r.val|)) (by
        filter_upwards [Measure.support_mem_ae (μ:=(p n).toMeasure)] with u hu
        exact max_le (abs_nonneg _) ((sub_le_sub_right (hs n u hu).2 _).trans (le_abs_self _)))
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hqt := ((continuous_subtype_val.tendsto r).comp hq).sub_const r.val
  rw [sub_self] at hqt
  have hqabs := hqt.abs
  rw [abs_zero] at hqabs
  have u0 : (∫ u,U u ∂a.toMeasure)=0 :=
    le_antisymm (le_of_tendsto_of_tendsto iU hqabs (.of_forall bU)) (integral_nonneg fun _=>le_max_left _ _)
  have aL := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _=>le_max_left _ _)
    (compact_int a.toMeasure lC)).mp l0
  have aU := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _=>le_max_left _ _)
    (compact_int a.toMeasure uC)).mp u0
  have lo (u : ↥Band) (hu : u∈a.toMeasure.support) : 0≤u.val := by
    have hh : L u=0 := Measure.support_subset_of_isClosed (isClosed_eq lC continuous_const) aL hu
    have ee : -u.val≤L u := le_max_right _ _
    linarith only [hh,ee]
  have up (u : ↥Band) (hu : u∈a.toMeasure.support) : u.val≤r.val := by
    have hh : U u=0 := Measure.support_subset_of_isClosed (isClosed_eq uC continuous_const) aU hu
    have ee : u.val-r.val≤U u := le_max_right _ _
    linarith only [hh,ee]
  obtain ⟨z,hz,hmax⟩ := Measure.isClosed_support.isCompact.exists_isMaxOn
    (show a.toMeasure.support.Nonempty from (show ∀ᵐ x ∂a.toMeasure,x∈a.toMeasure.support from
      Measure.support_mem_ae).exists)
    (continuous_subtype_val.continuousOn (s:=a.toMeasure.support))
  exact ⟨z,hz,fun u hu=>⟨lo u hu,hmax hu⟩,up z hz⟩

end SK

#print axioms SK.positiveClock_tendsto_retained
#print axioms SK.positiveClock_lower_original_static
#print axioms SK.original_left_compact_top_support

