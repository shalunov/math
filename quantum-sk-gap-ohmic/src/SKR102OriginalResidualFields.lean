module

public import SKR102PositiveOscillatorProbe
public import SKR102FixedLabeledOscillatorWord

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory Micro WardSpectral
namespace SK
open PhysicalRenewal.Mehl
variable {β : ℝ}
private theorem r102_positive_probe_bath_nn (hb : 0<β) {u w : ℝ} (hw : 0<w) (t : ℝ) :
    0≤r102ProbeBath β u w t := by
  simp only [r102ProbeBath,originalFoldedBath,Fintype.sum_unique,SKFock.periodicOsc,SKFock.foldedOsc]
  exact mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) (SKFock.foldedOsc_denom_pos hw hb).le)

/-- The actual calibrated positive oscillator supplies the global regular
bath input of the mixed-current join, uniformly on the physical circle. -/
theorem r102_pure_probe_physical_bath_geometry (hb : 0<β) {u w : ℝ}
    (hu : 0<u) (hw : 0<w) :
    Continuous (r102ProbeBath β u w) ∧ Function.Periodic (r102ProbeBath β u w) β ∧
      ∀ t, r102ProbeBath β u w t∈Icc (0:ℝ) (2*u/β^2) := by
  refine ⟨original_foldedBath_continuous (J:=Unit) (fun _=>hw) (fun _=>r102ProbeCoupling β u w) hb,?_,?_⟩
  · intro t
    simp only [r102ProbeBath,originalFoldedBath,Fintype.sum_unique]
    rw [SKFock.periodicOsc_period w β hb t]
  · intro t
    refine ⟨r102_positive_probe_bath_nn hb hw t,?_⟩
    let s := SKFock.physicalCutoffPhase β t
    have hr := SKFock.physicalCutoffPhase_range hb t
    have hs : s∈Icc (0:ℝ) β := ⟨hr.1,hr.2.le⟩
    have ep : r102ProbeBath β u w t=r102ProbeBath β u w s := by
      simp only [r102ProbeBath,originalFoldedBath,Fintype.sum_unique]
      rw [SKFock.periodicOsc_agree w β s hb hs]
      rfl
    rw [ep]
    have eq : (β^2/2)*(2*u/β^2)=u := by field_simp [hb.ne']
    apply le_of_mul_le_mul_left _ (show 0<β^2/2 by positivity)
    rw [r102_physical_probe_fold_on_clock hb hu hw hs,eq]
    exact (mul_le_mul_of_nonneg_left (thermal_unit hb hs hw.le).2 hu.le).trans_eq (mul_one _)
end SK
end
