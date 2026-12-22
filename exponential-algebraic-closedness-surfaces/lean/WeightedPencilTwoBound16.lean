module
public import WeightedPencilOldCharge16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
theorem two_bank_bound (c:ℂ):∃K:ℝ,0<K ∧ ∀{F:Plane→ℂ}{U:Set Plane},IsOpen U→AnalyticOnNhd ℂ F U→
    (∀p∈U,F p=0→¬F=ᶠ[𝓝 p]0)→∀(B:PatchBank F (regularCurve F U)){T:Set Plane},MeasurableSet T→T⊆U→
    B.area T≤ENNReal.ofReal K*((∫⁻z,fullTestedMass (equation (shear c) z) F (T.indicator (fun _=>1)))+
      (∫⁻z,fullTestedMass (equation (shear (c+1)) z) F (T.indicator (fun _=>1)))):=by
  obtain ⟨K,kp,est⟩:=two_slopes c
  refine ⟨K,kp,?_⟩;intro F U op a n B T tm tu
  apply area_count op a n B c kp _ tm tu
  intro S sm
  let Q(d:ℂ)(x:PatchBank.ParamSpace):ℝ≥0∞:=ENNReal.ofReal (S.indicator (fun _=>‖read d (B.vel x)‖^2) (B.point x))
  have me d: AEMeasurable (Q d) B.paramVolume:=by
    let L:SurfaceDensity:=fun p v=>S.indicator (fun _=>‖read d v‖^2) p
    change AEMeasurable (fun x=>ENNReal.ofReal (B.readL L x)) _
    apply ENNReal.measurable_ofReal.comp_aemeasurable
    have m:Measurable (fun q:Plane×Plane=>‖read d q.2‖^2):=(continuous_snd.fst.add (continuous_const.mul continuous_snd.snd)).norm.measurable.pow_const 2
    exact (B.meas_physical (L:=L) (show Measurable (uncurry L) from m.ite (measurable_fst sm) measurable_const)).aemeasurable
  rw [PatchBank.area,clipped_density B sm,clipped_density B sm,clipped_density B sm];change _≤ENNReal.ofReal K*((∫⁻x,Q c x ∂B.paramVolume)+(∫⁻x,Q (c+1) x ∂B.paramVolume));rw [←lintegral_add_left' (me c),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono;intro x
  by_cases m:B.point x∈S
  · dsimp only [Q,PatchBank.readL];simp only [indicator_of_mem m]
    rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_mul kp.le]
    exact ENNReal.ofReal_le_ofReal (est ..)
  · simp [Q,PatchBank.readL,m]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
