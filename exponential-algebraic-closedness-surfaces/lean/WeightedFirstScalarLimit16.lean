module
public import WeightedShearVolume16
public import StrictFirstOriginalCurrent16
public import WeightedFirstSparsePrice16
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Metric Function MeasureTheory Real
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open StrictCone StrictCone.Freeze15 Block16 Leaf16.First
variable {n k:ℕ}{V:Set (Point n)}
theorem curvature_test {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(v:Plane):
    Continuous (fun p=>curveLevi χ p v) ∧HasCompactSupport (fun p=>curveLevi χ p v):=by
  have d:Continuous (fderiv ℝ (fderiv ℝ χ)):=(sc.fderiv_right (m:=1) (by decide)).continuous_fderiv one_ne_zero
  have cc:Continuous (fun p=>curveLevi χ p v):=((d.clm_apply continuous_const).clm_apply continuous_const).add ((d.clm_apply continuous_const).clm_apply continuous_const)
  exact ⟨cc,hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x m=>by by_contra h;exact m (levi_off h v)) (isClosed_tsupport χ))⟩
theorem weighted_read_limit {F:ℝ→Plane→ℂ}{U T:Set Plane}(op:IsOpen U)(ct:IsCompact T)(tu:T⊆U)(c:ℂ)
    (B:PencilBank (shear c) U)(D:ℝ→ℝ)(H:ℝ→Plane→ℝ)(H₀:Plane→ℝ){χ:Plane→ℝ}
    (sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀p,0≤χ p)(st:tsupport χ⊆T){b:ℝ}(bp:0≤b)
    (hol:∀ᶠY:ℝ in atTop,0<D Y∧AnalyticOnNhd ℂ (F Y) U∧(∀p∈U,¬F Y=ᶠ[𝓝 p]0)∧ContinuousOn (H Y) U∧∀p∈T,|H Y p|≤b)
    (limit:∀p∈T,Tendsto (fun Y=>H Y p) atTop (𝓝 (H₀ p)))
    (paid:∀u>0,∀ᶠY:ℝ in atTop,(∫⁻z,ENNReal.ofReal |error (shear c) B (F Y) χ (H Y) (D Y) z|)≤ENNReal.ofReal u):
    let C:=fun Y=>∫⁻z,fullTestedMass (equation (shear c) z) (F Y) (fun p=>ENNReal.ofReal (χ p))
    (∀ᶠY:ℝ in atTop,C Y≠⊤) ∧
    Tendsto (fun Y=>(C Y).toReal/D Y) atTop (𝓝 ((∫p,H₀ p*curveLevi χ p (-c,1))/(2*Real.pi))):=by
  intro C
  let v:Plane:=(-c,1)
  let L:=fun p=>curveLevi χ p v
  have ⟨lc,lcpt⟩:=curvature_test sc hc v
  have off{p:Plane}(h:p∉T):L p=0:=levi_off (fun mem=>h (st mem)) _
  let G:=fun (Y:ℝ) p=>(U.indicator (H Y)) p * L p
  let Bnd:=fun p=>b*|L p|
  have ib:Integrable Bnd:=((lc.abs.integrable_of_hasCompactSupport lcpt.abs).const_mul b)
  have locRead Y (cc:ContinuousOn (H Y) U)(bd:∀p∈T,|H Y p|≤b):
      Measurable (U.indicator (H Y)) ∧ Integrable (G Y) ∧ ∀p,‖G Y p‖≤Bnd p:=by
    have gm:Measurable (U.indicator (H Y)):=cc.measurable_piecewise continuousOn_const op.measurableSet
    have upper(p):‖G Y p‖≤Bnd p:=by
      by_cases h:p∈T
      · simpa only [G,Bnd,indicator_of_mem (tu h),Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_right (bd p h) (abs_nonneg (L p))
      · simp [G,Bnd,off h]
    exact ⟨gm,ib.mono' (gm.mul lc.measurable).aestronglyMeasurable (ae_of_all _ upper),upper⟩
  let A:=fun Y=>∫p,G Y p
  have conv:Tendsto A atTop (𝓝 (∫p,H₀ p*L p)):=by
    apply tendsto_integral_filter_of_dominated_convergence Bnd (hol.mono fun Y a=>(locRead Y a.2.2.2.1 a.2.2.2.2).2.1.aestronglyMeasurable)
      (hol.mono fun Y a=>ae_of_all _ (locRead Y a.2.2.2.1 a.2.2.2.2).2.2) ib
    apply ae_of_all;intro p;by_cases hit:p∈T
    · simpa only [G,indicator_of_mem (tu hit)] using (limit p hit).mul_const (L p)
    · simp only [G,off hit,mul_zero];exact tendsto_const_nhds
  have close(ε:ℝ)(ep:0<ε):∀ᶠY:ℝ in atTop,C Y≠⊤∧|(2*Real.pi)*(C Y).toReal/D Y-A Y|≤ε:=by
    filter_upwards [hol,paid ε ep] with Y h pay
    have ⟨gm,int,bd⟩:=locRead Y h.2.2.2.1 h.2.2.2.2
    have ss:(shear c) (0,1)=v:=by change ((0:ℂ)-c*1,1)=(-c,1);simp
    have eq:(∫p in U,G Y p)=A Y:=by
      change (∫p in U,G Y p)=∫p,G Y p
      rw [←integral_indicator op.measurableSet];apply integral_congr_ae;apply ae_of_all;intro p
      by_cases pm:p∈U
      · rw [indicator_of_mem pm]
      · simp only [G,indicator_of_notMem pm,zero_mul]
    have pr:=true_read (shear c) op B h.2.1 (fun p pm _=>h.2.2.1 p pm) χ (U.indicator (H Y)) sc hc nn (st.trans tu) gm
      (by rw [ss];exact int.integrableOn) h.1 (by simpa only [error_trim] using pay)
    refine ⟨pr.1,?_⟩;simpa only [shear_jacobian,one_mul,ss,←eq,max_eq_left ep.le,G,L,C] using pr.2
  refine ⟨(close 1 zero_lt_one).mono fun Y h=>h.1,?_⟩
  have zero:Tendsto (fun Y=>(2*Real.pi)*(C Y).toReal/D Y-A Y) atTop (𝓝 0):=by
    rw [Metric.tendsto_nhds];intro ε ep
    filter_upwards [close (ε/2) (by positivity)] with Y h
    simpa only [Real.dist_eq,sub_zero] using h.2.trans_lt (half_lt_self ep)
  have together:= ((zero.add conv).div_const (2*Real.pi))
  convert together using 1
  · funext Y;simp only [sub_add_cancel];ring_nf;field_simp [Real.pi_ne_zero] <;> ring
  · rw [zero_add]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
