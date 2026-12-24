module
public import IUPrintedEntropyDualClippedStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology Classical
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]
variable {I : Set {s : Set X // MeasurableSet s}}

def certificateSup (I : Set {s : Set X // MeasurableSet s}) : ℝ≥0∞ :=
  ⨆ b : {b // IsReciprocalCertificate π I b}, functionEntropy π b.val

theorem entropyRegMin_monotone (hI : I.Nonempty) : Monotone (entropyRegMin π I) := by
  intro i j hij
  obtain ⟨a,ha,hEq⟩ := entropyRegMin_realized π hI j
  rw [←hEq]
  refine (entropyRegMin_lower π ha i).trans ?_
  have hu := entropyClosedHull_subset_unit π I ha
  exact integral_mono_ae (regularizedLogLoss_integrable π (entropyEps_pos i) hu)
    (regularizedLogLoss_integrable π (entropyEps_pos j) hu)
    (((entropyUnitInterval_iff π a).mp hu).mono fun _ h =>
      regularizedLogLoss_antitone_eps (entropyEps_pos j) (entropyEps_antitone hij) h.1 h.2)

theorem entropyValue_le_certificateSup (hI : I.Nonempty) :
    entropyValue π I ≤ certificateSup π I := by
  apply iSup_le
  intro n
  have hlog : Tendsto (fun k => Real.log (1+entropyEps k)) atTop (𝓝 0) := by
    rw [← Real.log_one]
    exact (Real.continuousAt_log one_ne_zero).tendsto.comp (by
      simpa only [add_zero] using entropyEps_tendsto_zero.const_add (1:ℝ))
  have hconv : Tendsto (fun k => ENNReal.ofReal (entropyRegMin π I n-Real.log (1+entropyEps k)))
      atTop (𝓝 (ENNReal.ofReal (entropyRegMin π I n))) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hlog :
        Tendsto (fun k=>entropyRegMin π I n-Real.log (1+entropyEps k)) atTop _))
  apply le_of_tendsto hconv
  filter_upwards [eventually_ge_atTop n] with k hnk
  obtain ⟨a,ha,he⟩ := entropyRegMin_realized π hI k
  have hcert := regularizedMin_clipped_certificate π (entropyEps_pos k) ha
    (fun c hc=>he.trans_le (entropyRegMin_lower π hc k))
  calc
    _ ≤ ENNReal.ofReal (regularizedLogIntegral π (entropyEps k) a-Real.log (1+entropyEps k)) := by
      rw [he]
      exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (entropyRegMin_monotone π hI hnk) _)
    _ ≤ functionEntropy π (clippedReciprocalCandidate π (entropyEps k) a) :=
      clippedCandidate_entropy_ge π (entropyEps_pos k) (entropyClosedHull_subset_unit π I ha)
    _ ≤ certificateSup π I := le_iSup (fun b : {b // IsReciprocalCertificate π I b} =>
      functionEntropy π b.val) ⟨_,hcert⟩

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.entropyValue_le_certificateSup
