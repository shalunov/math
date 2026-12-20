module
public import SKCanonicalOriginalLower
public import SKR102CanonicalRingIteration
public import SKR102OrderedLeftRecovery

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK.ProjectedOverlap

/-- The original pressure's strict-branch lower at a true stationary
    canonical ring fixed point, in ordinary time units. The stationary
    branch and strict mass are premises; no physical optimizer or selected
    pressure hypothesis remains in this direction. -/
theorem actual_amp_one_canonical_stationary_lower {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β)
    (C : Kern) {c : ℝ→ℝ} (per : Function.Periodic c β) (h₀ : ∀ s,0≤c s)
    (repr : C =ᵐ[clock2] r102CircleDyad β c)
    (fixed : r102CanonicalRingMap Γ β 1 hg.le hb C = C)
    (strict : (∫ t in (0:ℝ)..β,c t)<1) :
    ringFree Γ β (ringField β 1 C)-circleScale β 1*‖C‖^2 ≤ ampLimit Γ β 1 := by
  have hc₀ : ∀ᵐ u ∂clock2,0≤ringField β 1 C u := by
    filter_upwards [repr,Lp.coeFn_smul (2*circleScale β 1) C] with u hr hs
    change ringField β 1 C u=(2*circleScale β 1)*C u at hs
    rw [hs,hr]
    exact mul_nonneg (by unfold circleScale; positivity) (h₀ _)
  have e := r102_canonical_map_ae hg.le hb 1 C
  rw [fixed] at e
  have ep : r102RingCov Γ β (ringField β 1 C) =ᵐ[clock2] r102CircleDyad β c := e.symm.trans repr
  let χ := ∫ t in (0:ℝ)..β,c t
  let d := χ/β
  have hd : 0≤d := div_nonneg (intervalIntegral.integral_nonneg hb.le (fun t _=>h₀ t)) hb.le
  have hm : β*d=χ := by unfold d; rw [mul_comm,div_mul_cancel₀ _ hb.ne']
  apply actual_amp_one_strict_ferromagnetic_lower hg hb C hc₀ hd (by rw [hm]; exact strict)
  · filter_upwards [Measure.ae_ae_of_ae_prod ep] with x hx
    rw [integral_congr_ae hx]
    apply le_of_eq
    apply mul_left_cancel₀ hb.ne'
    exact (r102_circle_row_mass hb per x).trans hm.symm
  · have es : ∀ᵐ u ∂clock2,r102RingCov Γ β (ringField β 1 C) (u.2,u.1) =
        r102CircleDyad β c (u.2,u.1) := (Measure.measurePreserving_swap (μ:=clock) (ν:=clock)).quasiMeasurePreserving.ae ep
    filter_upwards [Measure.ae_ae_of_ae_prod es] with y hy
    rw [integral_congr_ae hy]
    apply le_of_eq
    apply mul_left_cancel₀ hb.ne'
    exact (r102_circle_col_mass hb per y).trans hm.symm

end SK.ProjectedOverlap
end
end
#print axioms SK.ProjectedOverlap.actual_amp_one_canonical_stationary_lower
