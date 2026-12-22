module
public import WeightedGlobalPhysicalPL16
public import WeightedProjectedMass16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
variable {F:PhysPlane→ℂ}{U S:Set PhysPlane}
def PatchBank.area (B:PatchBank F S):Measure PhysPlane:=B.densityMeasure (fun _ v=>‖v‖^2)
theorem PatchBank.area_ball (B:PatchBank F S)(p:Plane)(r:ℝ):B.area (closedBall p r)=∑'i,chartArea p r (B.C i).φ (B.piece i):=by
  rw [area,B.density_apply _ measurableSet_closedBall,PatchBank.action];apply tsum_congr;intro i
  unfold chartArea;rw [←lintegral_indicator (B.pm i),←lintegral_indicator (meas_part (B.pm i) ((B.C i).φa.continuousOn.mono inter_subset_left) measurableSet_closedBall)]
  apply lintegral_congr;intro z
  by_cases m:z∈B.piece i <;>by_cases b:(B.C i).φ z∈closedBall p r <;>simp [m,b,surfaceIntegrand,speed]
theorem PatchBank.cost_total (B:PatchBank F S)(p:Plane)(r:ℝ)(l:ℂ):
    (∫⁻x,ENNReal.ofReal |B.readL (ambientFlux (probe p r) (pencil p l)) x| ∂B.paramVolume)=
    ∑'i,∫⁻z in B.piece i,projectedFlux p (probe p r) (B.C i).φ l z:=by
  rw [B.volume_lintegral];apply tsum_congr;intro i;apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict (B.pm i)] with z hz
  simp only [projectedFlux,true_flux ((B.C i).φa z hz.1) ((probe_smooth p r).differentiable (by decide) _) (pencil_an p l _).differentiableAt];rfl
theorem full_probe_cost {p:Plane}{r:ℝ}(rp:0<r)(A:FullPointNormalization F p)(B:PatchBank F (regularCurve F U))
    (op:IsOpen U)(an:AnalyticOnNhd ℂ F U)(active:∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)(ins:closedBall p r ⊆U):
    ∀ᵐl:ℂ,ENNReal.ofReal (2*Real.pi)≤∫⁻x,ENNReal.ofReal |B.readL (ambientFlux (probe p r) (pencil p l)) x| ∂B.paramVolume:=by
  have ts:tsupport (probe p r)⊆closedBall p r:=by
    apply closure_minimal _ isClosed_closedBall;intro q m;by_contra! out
    exact m ((probe_high rp (by simpa [mem_closedBall,dist_eq_norm] using out)).eq_of_nhds)
  have hc:HasCompactSupport (probe p r):=(isCompact_closedBall p r).of_isClosed_subset isClosed_closure ts
  filter_upwards [ae_full_pencil A] with l h
  have pl:=global_physical_pl op an (fun q _=>pencil_an p l q) active B (probe_smooth p r) (fun q=>probe_nn p q r) hc (ts.trans ins)
  have low:1≤fullTestedMass F (pencil p l) (fun q=>ENNReal.ofReal (probe p r q)):=by
    have e:=ENNReal.le_tsum (f:=fun q=>ENNReal.ofReal (probe p r q)*(fullMass F (pencil p l) q:ℝ≥0∞)) p
    rw [probe_center,ENNReal.ofReal_one,one_mul] at e;exact (by exact_mod_cast h : (1:ℝ≥0∞)≤_).trans e
  have realLow:1≤(fullTestedMass F (pencil p l) (fun q=>ENNReal.ofReal (probe p r q))).toReal:=by simpa using ENNReal.toReal_mono pl.2.2 low
  have b:=norm_integral_le_integral_norm (μ:=B.paramVolume) (B.readL (ambientFlux (probe p r) (pencil p l)))
  simp only [Real.norm_eq_abs,pl.2.1,abs_mul,abs_neg,abs_of_nonneg (show 0≤2*Real.pi by positivity),abs_of_nonneg ENNReal.toReal_nonneg] at b
  rw [←ofReal_integral_eq_lintegral_ofReal pl.1.abs (Filter.Eventually.of_forall (fun _=>abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_right (by positivity) realLow).trans b)
theorem physical_area_lower:
    ∃K:ℝ≥0∞,K≠⊤ ∧ ∀{F:PhysPlane→ℂ}{U:Set PhysPlane},IsOpen U→AnalyticOnNhd ℂ F U→
      (∀q∈U,F q=0→¬F=ᶠ[𝓝 q]0)→∀B:PatchBank F (regularCurve F U),∀{p:PhysPlane}{r:ℝ},0<r→
      closedBall p r ⊆ U→F p=0→ENNReal.ofReal (r^2)*(ENNReal.ofReal (2*Real.pi)*volume (ball (0:ℂ) 1))≤K*B.area (closedBall p r):=by
  obtain ⟨K,fin,est⟩:=integrated_probe;refine ⟨K,fin,?_⟩;intro F U op an active B p r rp ins zero
  have pu:=ins (mem_closedBall_self rp.le)
  obtain ⟨A⟩:=full_point_normalization (an p pu) zero (active p pu zero)
  have cost:=full_probe_cost rp A B op an active ins
  let J(i:ℕ)(l:ℂ):ℝ≥0∞:=∫⁻z in B.piece i,projectedFlux p (probe p r) (B.C i).φ l z
  have ja(i:ℕ):AnalyticOnNhd ℂ (B.C i).φ (B.piece i):=(B.C i).φa.mono inter_subset_left
  have jm(i):Measurable (J i):=projected_meas p (probe_smooth p r) (B.pm i) (ja i)
  have lb:ENNReal.ofReal (2*Real.pi)*volume (ball (0:ℂ) 1)≤∫⁻l in ball (0:ℂ) 1,∑'i,J i l:=by
    rw [←Measure.restrict_apply_univ (μ:=volume),←lintegral_const]
    apply lintegral_mono_ae;filter_upwards [ae_restrict_of_ae cost] with l h using h.trans_eq (B.cost_total p r l)
  apply (mul_le_mul_right lb (ENNReal.ofReal (r^2))).trans
  rw [lintegral_tsum (fun i=>(jm i).aemeasurable),B.area_ball,←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (fun i=>est p rp (B.pm i) (ja i))
end EAC.ResultI.Weighted15.Divisor16
end
