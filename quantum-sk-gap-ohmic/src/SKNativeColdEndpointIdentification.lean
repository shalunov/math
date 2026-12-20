module
public import SKNativeR102ColdSpectrum

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical Topology
namespace SK

/-- No choice of spectral realization survives after identifying the
source-normalized cold lag: a canonical spectral probability representing
the same response is literally the actual limiting measure. -/
theorem cold_actual_measure_same_as_source {actual canonical : SpectrumP}
    (ha : NonnegFreq actual) (hc : NonnegFreq canonical)
    {C : ℝ→ℝ} (hactual : ∀ t≥0,C t=coldLaplaceLag actual t)
    (hcanonical : C=Passive.line (canonical : Measure ℝ)) :
    actual=canonical := by
  apply cold_laplace_unique ha hc
  intro k
  have hk : (0:ℝ)≤k := Nat.cast_nonneg k
  rw [←hactual _ hk, hcanonical]
  unfold Passive.line coldLaplaceLag
  apply integral_congr_ae (Eventually.of_forall fun w=>?_ )
  rw [abs_of_nonneg hk]
  congr 1
  ring

/-- Transport the exact gap on the actual limiting local folded measure,
not the supports of finite systems or a global Hamiltonian gap. -/
theorem cold_actual_local_gap {actual canonical : SpectrumP}
    (ha : NonnegFreq actual) (hc : NonnegFreq canonical)
    {C : ℝ→ℝ} (hactual : ∀ t≥0,C t=coldLaplaceLag actual t)
    (hcanonical : C=Passive.line (canonical : Measure ℝ))
    (hGap : Passive.Gap (canonical : Measure ℝ)) :
    Passive.Gap (actual : Measure ℝ) :=
  (cold_actual_measure_same_as_source ha hc hactual hcanonical).symm ▸ hGap

/-- Transfer the source Ohmic cumulative normalization, with exactly
the coefficient v/(2π) and the open-at-zero interval (0,w]. Its analytic
canonical derivation is an explicit input, separate from physical weak
identification. -/
theorem cold_actual_ohmic_cumulative {actual canonical : SpectrumP}
    (ha : NonnegFreq actual) (hc : NonnegFreq canonical)
    {C : ℝ→ℝ} (hactual : ∀ t≥0,C t=coldLaplaceLag actual t)
    (hcanonical : C=Passive.line (canonical : Measure ℝ)) (v : ℝ)
    (hOhmic : Tendsto (fun w : ℝ=>((canonical : Measure ℝ) (Ioc 0 w)).toReal/w^2)
      (𝓝[>] 0) (𝓝 (v/(2*Real.pi)))) :
    Tendsto (fun w : ℝ=>((actual : Measure ℝ) (Ioc 0 w)).toReal/w^2)
      (𝓝[>] 0) (𝓝 (v/(2*Real.pi))) :=
  (cold_actual_measure_same_as_source ha hc hactual hcanonical).symm ▸ hOhmic

/-- The actual cold susceptibility is the exact ordinary-time mass.
The factor two is from the two-sided physical line, not a unit-clock
or divided-by-beta convention. -/
theorem cold_actual_susceptibility {ν : SpectrumP} (hν : NonnegFreq ν)
    (hZero : (ν : Measure ℝ) {0}=0) {C : ℝ→ℝ}
    (he : Function.Even C) (hI : Integrable C)
    (h : ∀ t≥0,C t=coldLaplaceLag ν t) :
    Integrable (fun w=>2/w) (ν : Measure ℝ) ∧
      (∫ t,C t)=∫ w,2/w ∂(ν : Measure ℝ) := by
  have hEq : C=Passive.line (ν : Measure ℝ) := by
    funext t
    have ht : C |t|=C t := by
      by_cases h' : 0≤t
      · rw [abs_of_nonneg h']
      · rw [abs_of_neg (lt_of_not_ge h'),he t]
    rw [← ht,h _ (abs_nonneg _)]
    unfold coldLaplaceLag Passive.line
    apply integral_congr_ae (Eventually.of_forall fun w=>?_ )
    congr 1
    ring
  have hPos : ∀ᵐ w ∂(ν : Measure ℝ),0<w := by
    have hNE : ∀ᵐ w ∂(ν : Measure ℝ),w≠0 := by
      rw [ae_iff]
      have heq : {w : ℝ | ¬ w≠0}={0} := by ext w; simp
      rwa [heq]
    exact (hν.and hNE).mono (fun w hw=>lt_of_le_of_ne hw.1 (Ne.symm hw.2))
  obtain ⟨h1,h2,_⟩ := Transfer.spectral_integral hPos (hEq ▸ hI)
  refine ⟨h1,?_⟩
  rw [hEq]
  exact h2

end SK
end

#print axioms SK.cold_actual_measure_same_as_source
#print axioms SK.cold_actual_local_gap
#print axioms SK.cold_actual_ohmic_cumulative
#print axioms SK.cold_actual_susceptibility
