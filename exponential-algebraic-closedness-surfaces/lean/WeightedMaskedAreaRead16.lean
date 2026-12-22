module
public import WeightedPhysicalAreaLower16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:PhysPlane→ℂ}{U S L:Set PhysPlane}
theorem probe_ts {p:Plane}{r:ℝ}(rp:0<r):tsupport (probe p r)⊆closedBall p r:=by
  apply closure_minimal _ isClosed_closedBall;intro q m;by_contra! out
  exact m ((probe_high rp (by simpa [mem_closedBall,dist_eq_norm] using out)).eq_of_nhds)
theorem full_center_cost {p:Plane}(A:FullPointNormalization F p)(B:PatchBank F (regularCurve F U))
    (op:IsOpen U)(an:AnalyticOnNhd ℂ F U)(active:∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)
    {χ:Plane→ℝ}(sc:ContDiff ℝ 2 χ)(hc:HasCompactSupport χ)(nn:∀x,0≤χ x)(ins:tsupport χ ⊆U)(one:χ p=1):
    ∀ᵐl:ℂ,ENNReal.ofReal (2*Real.pi)≤∫⁻x,ENNReal.ofReal |B.readL (ambientFlux χ (pencil p l)) x| ∂B.paramVolume:=by
  filter_upwards [ae_full_pencil A] with l h
  have pl:=global_physical_pl op an (fun q _=>pencil_an p l q) active B sc nn hc ins
  have low:1≤fullTestedMass F (pencil p l) (fun q=>ENNReal.ofReal (χ q)):=by
    have e:=ENNReal.le_tsum (f:=fun q=>ENNReal.ofReal (χ q)*(fullMass F (pencil p l) q:ℝ≥0∞)) p
    rw [one,ENNReal.ofReal_one,one_mul] at e;exact (by exact_mod_cast h : (1:ℝ≥0∞)≤_).trans e
  have realLow:1≤(fullTestedMass F (pencil p l) (fun q=>ENNReal.ofReal (χ q))).toReal:=by simpa using ENNReal.toReal_mono pl.2.2 low
  have b:=norm_integral_le_integral_norm (μ:=B.paramVolume) (B.readL (ambientFlux χ (pencil p l)))
  simp only [Real.norm_eq_abs,pl.2.1,abs_mul,abs_neg,abs_of_nonneg (show 0≤2*Real.pi by positivity),abs_of_nonneg ENNReal.toReal_nonneg] at b
  rw [←ofReal_integral_eq_lintegral_ofReal pl.1.abs (Filter.Eventually.of_forall (fun _=>abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_right (by positivity) realLow).trans b)
theorem PatchBank.masked_read (B:PatchBank F S)(p:Plane)(r:ℝ)(l:ℂ)(lm:MeasurableSet L)
    (χ:Plane→ℝ)(read:∀q,F q=0→fderiv ℝ χ q=if q∈L then fderiv ℝ (probe p r) q else 0):
    (∫⁻x,ENNReal.ofReal |B.readL (ambientFlux χ (pencil p l)) x| ∂B.paramVolume)=
    ∑'i,∫⁻z in B.piece i∩(B.C i).φ ⁻¹' L,projectedFlux p (probe p r) (B.C i).φ l z:=by
  rw [B.volume_lintegral];apply tsum_congr;intro i
  rw [←lintegral_indicator (B.pm i),←lintegral_indicator (meas_part (B.pm i) ((B.C i).φa.continuousOn.mono inter_subset_left) lm)]
  apply lintegral_congr;intro z
  by_cases m:z∈B.piece i
  · have zo:=((B.C i).reads z m.1).1
    rw [indicator_of_mem m]
    change ENNReal.ofReal |ambientFlux χ (pencil p l) ((B.C i).φ z) (deriv (B.C i).φ z)|=_
    by_cases c:(B.C i).φ z∈L
    · rw [indicator_of_mem (show z∈B.piece i∩(B.C i).φ ⁻¹' L from ⟨m,c⟩)]
      simp only [projectedFlux,true_flux ((B.C i).φa z m.1) ((probe_smooth p r).differentiable (by decide) _) (pencil_an p l _).differentiableAt,ambientFlux,read _ zo,if_pos c]
    · rw [indicator_of_notMem (show z∉B.piece i∩(B.C i).φ ⁻¹' L from fun v=>c v.2)]
      simp [ambientFlux,read _ zo,c]
  · rw [indicator_of_notMem m,indicator_of_notMem (show z∉B.piece i∩(B.C i).φ ⁻¹' L from fun v=>m v.1)]
theorem PatchBank.masked_area (B:PatchBank F S)(p:Plane)(r:ℝ)(lm:MeasurableSet L):
    B.area (closedBall p r∩L)=∑'i,chartArea p r (B.C i).φ (B.piece i∩(B.C i).φ ⁻¹' L):=by
  rw [area,B.density_apply _ (measurableSet_closedBall.inter lm),PatchBank.action];apply tsum_congr;intro i
  unfold chartArea;have ct:ContinuousOn (B.C i).φ (B.piece i):=(B.C i).φa.continuousOn.mono inter_subset_left
  rw [←lintegral_indicator (meas_part (B.pm i) ct lm),←lintegral_indicator (meas_part (B.pm i) ct (measurableSet_closedBall.inter lm))]
  apply lintegral_congr;intro z
  by_cases m:z∈B.piece i <;>by_cases b:(B.C i).φ z∈closedBall p r <;>by_cases c:(B.C i).φ z∈L <;>simp [m,b,c,surfaceIntegrand,speed]
end EAC.ResultI.Weighted15.Divisor16
end
