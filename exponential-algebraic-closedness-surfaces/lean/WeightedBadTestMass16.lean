module
public import WeightedSpatialGate16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.DepthCut
theorem bad_cut_mass {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀q,0≤χ q):
    ∃k:ℝ,0≤k∧∀{F g:Plane→ℂ}{U T:Set Plane},IsOpen U→AnalyticOnNhd ℂ F U→AnalyticOnNhd ℂ g U→
    (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→tsupport χ⊆U→MeasurableSet T→tsupport χ⊆T→
    ∀B:PatchBank F (regularCurve F U),∀ψ:Plane→ℝ,(∀q,0≤ψ q)→(∀q∈tsupport χ,ψ q=1)→∀c>0,∀η>0,
    let u:=asGate c g;let cut:=badCut χ c g
    (∫⁻x,ENNReal.ofReal |curveLevi cut (B.point x) (B.vel x)| ∂B.paramVolume)≤
      ENNReal.ofReal k*B.area (T∩depthRegion U g (Real.exp (-2/c))) + ENNReal.ofReal η*B.area T +
      toll B χ (fun q v=>|curveLevi u q v|)+ENNReal.ofReal (2*k^2/η)*toll B ψ (formEnergy u):=by
  obtain ⟨k,kp,bound⟩:=spatial_gate sc hc nn;refine ⟨k,kp,?_⟩
  intro F g U T op af ag act su tm st B ψ ψn ψone c cp η ep u cut
  let E:=T∩depthRegion U g (Real.exp (-2/c))
  have em:MeasurableSet E:=tm.inter (depthRegion_meas op ag.continuousOn _)
  let cell(R:Set Plane)(x:PatchBank.ParamSpace):ℝ≥0∞:=R.indicator (fun _=>ENNReal.ofReal (‖B.vel x‖^2)) (B.point x)
  have ma(R:Set Plane)(rm:MeasurableSet R):AEMeasurable (cell R) B.paramVolume:=by
    let t:SurfaceDensity:=fun q v=>R.indicator (fun _=>1) q * ‖v‖^2
    have m:Measurable (uncurry t):=((measurable_const.indicator rm).comp measurable_fst).mul (measurable_snd.norm.pow_const 2)
    have eq:(cell R)=fun x=>ENNReal.ofReal (B.readL t x):=by
      ext x;by_cases a:B.point x∈R <;>simp [cell,t,PatchBank.readL,a]
    rw [eq];exact ENNReal.measurable_ofReal.comp_aemeasurable (B.meas_physical m).aemeasurable
  have ca(R:Set Plane)(rm:MeasurableSet R):(∫⁻x,cell R x ∂B.paramVolume)=B.area R:=B.region_action (fun _ v=>‖v‖^2) rm
  let lev(x:PatchBank.ParamSpace):=ENNReal.ofReal (χ (B.point x)*|curveLevi u (B.point x) (B.vel x)|)
  let en(x:PatchBank.ParamSpace):=ENNReal.ofReal (ψ (B.point x)*formEnergy u (B.point x) (B.vel x))
  have ml:AEMeasurable lev B.paramVolume:=by
    let L:=B.readL (pairLevi χ u)
    have li:Integrable L B.paramVolume:=(green_near op af act B sc hc su (fun q qm=>gate_sm cp (ag q qm))).2.1
    have eq:lev=fun x=>ENNReal.ofReal |L x|:=by ext x;simp [lev,L,PatchBank.readL,pairLevi,abs_mul,abs_of_nonneg (nn _)]
    rw [eq];exact ENNReal.measurable_ofReal.comp_aemeasurable li.abs.aestronglyMeasurable.aemeasurable
  calc _≤∫⁻x,ENNReal.ofReal k*cell E x+ENNReal.ofReal η*cell T x+lev x+ENNReal.ofReal (2*k^2/η)*en x ∂B.paramVolume:=by
          apply lintegral_mono_ae;filter_upwards [B.volume_mem] with x xm
          by_cases qs:B.point x∈tsupport χ
          · have qu:=su qs;have qt:=st qs
            have j:=bound ag su c cp η ep _ qu (B.vel x)
            have pψ:=ψone _ qs
            have en0:0≤formEnergy u (B.point x) (B.vel x):=add_nonneg (sq_nonneg _) (sq_nonneg _)
            have cv:0≤2*k^2/η:=by positivity
            have base:0≤χ (B.point x)*|curveLevi u (B.point x) (B.vel x)|:=mul_nonneg (nn _) (abs_nonneg _)
            dsimp only [lev,en];rw [pψ,one_mul]
            by_cases low:‖g (B.point x)‖≤Real.exp (-2/c)
            · have qe:B.point x∈E:=⟨qt,qu,low⟩
              simp only [if_pos low,add_mul] at j
              simp only [cell,indicator_of_mem qe,indicator_of_mem qt]
              exact (ENNReal.ofReal_le_ofReal j).trans_eq (by simp (disch:=positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul] <;> rfl)
            · have qe:B.point x∉E:=fun d=>low d.2.2
              simp only [if_neg low,zero_add] at j
              simp only [cell,indicator_of_notMem qe,indicator_of_mem qt,mul_zero,zero_add]
              exact (ENNReal.ofReal_le_ofReal j).trans_eq (by simp (disch:=positivity) only [ENNReal.ofReal_add,ENNReal.ofReal_mul] <;> rfl)
          · have no:B.point x∉tsupport cut:=fun m=>qs ((bad_cutoff sc hc nn su ag cp).2.2.1 m)
            simp only [levi_off no,abs_zero,ENNReal.ofReal_zero];exact bot_le
       _=_:=by
          have m1:AEMeasurable (fun x=>ENNReal.ofReal k*cell E x) B.paramVolume:=aemeasurable_const.mul (ma E em)
          have m2:AEMeasurable (fun x=>ENNReal.ofReal k*cell E x+ENNReal.ofReal η*cell T x) B.paramVolume:=m1.add (aemeasurable_const.mul (ma T tm))
          have m3:AEMeasurable (fun x=>ENNReal.ofReal k*cell E x+ENNReal.ofReal η*cell T x+lev x) B.paramVolume:=m2.add ml
          rw [lintegral_add_left' m3,lintegral_add_left' m2,lintegral_add_left' m1,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ca E em,ca T tm]
          rfl
end EAC.ResultI.Weighted15.Divisor16.DepthCut
end
