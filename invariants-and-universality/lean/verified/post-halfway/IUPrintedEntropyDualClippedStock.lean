module
public import IUPrintedEntropyDualRepresentativeStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology Classical
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

omit [IsProbabilityMeasure π] in
theorem clippedCandidate_measurable (ε : ℝ) (a : EntropyL1 π) :
    Measurable (clippedReciprocalCandidate π ε a) :=
  measurable_const.min ((entropyUnitRepresentative_measurable π a).add_const ε)

omit [IsProbabilityMeasure π] in
theorem clippedCandidate_bounds {ε : ℝ} (hε : 0<ε) (a : EntropyL1 π) (x : X) :
    0<min 1 ε ∧ min 1 ε≤clippedReciprocalCandidate π ε a x ∧ clippedReciprocalCandidate π ε a x≤1 :=
  ⟨lt_min zero_lt_one hε,min_le_min le_rfl (by linarith [(entropyUnitRepresentative_bounds π a x).1]),
    min_le_left _ _⟩

theorem clippedCandidate_inverse_integrable {ε : ℝ} (hε : 0<ε) (a : EntropyL1 π) :
    Integrable (fun x=> (clippedReciprocalCandidate π ε a x)⁻¹) π := by
  apply Integrable.of_bound (clippedCandidate_measurable π ε a).inv.aestronglyMeasurable (min 1 ε)⁻¹
  exact Eventually.of_forall fun x => by
    have h := clippedCandidate_bounds π hε a x
    change ‖(clippedReciprocalCandidate π ε a x)⁻¹‖ ≤ (min 1 ε)⁻¹
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (h.1.le.trans h.2.1)),←one_div,←one_div]
    exact div_le_div_of_nonneg_left zero_le_one h.1 h.2.1

private theorem regularizedInverse_clipping_error {u ε : ℝ} (_hu0 : 0≤u) (hu1 : u≤1) (he : 0<ε) :
    (min 1 (u+ε))⁻¹ ≤ (u+ε)⁻¹+ε/(1+ε) := by
  by_cases h : u+ε≤1
  · rw [min_eq_right h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_left (le_of_not_ge h),inv_one]
    have heq : (1+ε)⁻¹+ε/(1+ε)=1 := by
      field_simp
    have hle : (1+ε)⁻¹≤(u+ε)⁻¹ := by
      rw [←one_div,←one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
    calc
      (1:ℝ) = (1+ε)⁻¹+ε/(1+ε) := heq.symm
      _ ≤ (u+ε)⁻¹+ε/(1+ε) := add_le_add hle le_rfl

theorem regularizedMin_clipped_certificate {ε : ℝ} (hε : 0<ε)
    {I : Set {s : Set X // MeasurableSet s}} {a : EntropyL1 π}
    (ha : a∈entropyClosedHull π I)
    (hMin : ∀ c∈entropyClosedHull π I, regularizedLogIntegral π ε a ≤ regularizedLogIntegral π ε c) :
    IsReciprocalCertificate π I (clippedReciprocalCandidate π ε a) := by
  let b := clippedReciprocalCandidate π ε a
  let A := entropyUnitRepresentative π a
  let g (x : X) := (A x+ε)⁻¹
  let c := ε/(1+ε)
  have hc : 0≤c := by dsimp [c]; positivity
  have hp (x : X) : 0<b x := let h := clippedCandidate_bounds π hε a x; h.1.trans_le h.2.1
  refine ⟨clippedCandidate_measurable π ε a,fun x=>⟨hp x,(clippedCandidate_bounds π hε a x).2.2⟩,?_⟩
  intro J hJ
  have hg : Integrable g π := by
    apply Integrable.of_bound ((entropyUnitRepresentative_measurable π a).add_const ε).inv.aestronglyMeasurable ε⁻¹
    exact Eventually.of_forall fun x => by
      have hx := (entropyUnitRepresentative_bounds π a x).1
      change ‖(A x+ε)⁻¹‖≤ε⁻¹
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith)),←one_div,←one_div]
      exact div_le_div_of_nonneg_left zero_le_one hε (by linarith)
  have hi : Integrable (fun x=> (b x)⁻¹) π := clippedCandidate_inverse_integrable π hε a
  have hM := regularizedMin_inverse_set_upper π hε ha hMin hJ
  have hclip (x : X) : (b x)⁻¹≤g x+c := regularizedInverse_clipping_error
    (entropyUnitRepresentative_bounds π a x).1 (entropyUnitRepresentative_bounds π a x).2 hε
  have hh := integral_mono (μ:=π.restrict J.val) hi.restrict (hg.restrict.add (integrable_const c)) hclip
  have hAdd := integral_add (μ:=π.restrict J.val) hg.restrict (integrable_const c)
  change (∫ x in J.val, (b x)⁻¹ ∂π)≤(∫ x in J.val, g x+c ∂π) at hh
  rw [hAdd,integral_const] at hh
  have hμ : (π.restrict J.val).real univ ≤ 1 := by
    rw [measureReal_def,Measure.restrict_apply_univ,←ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans_eq measure_univ)
  have hEq : (1+ε)⁻¹+c=1 := by dsimp [c]; field_simp
  have hh' : (∫ x in J.val, (b x)⁻¹ ∂π)≤1 := by
    refine hh.trans ?_
    change (∫ x in J.val, g x ∂π)+(π.restrict J.val).real univ*c ≤ 1
    rw [← hEq]
    exact add_le_add hM ((mul_le_mul_of_nonneg_right hμ hc).trans_eq (one_mul c))
  rw [← ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall fun x=>inv_nonneg.mpr (hp x).le)]
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh'

theorem clippedCandidate_entropy_ge {ε : ℝ} (hε : 0<ε)
    {a : EntropyL1 π} (ha : a∈entropyUnitInterval π) :
    ENNReal.ofReal (regularizedLogIntegral π ε a-Real.log (1+ε)) ≤
      functionEntropy π (clippedReciprocalCandidate π ε a) := by
  let b := clippedReciprocalCandidate π ε a
  let k := min 1 ε
  have hk : 0<k := lt_min zero_lt_one hε
  have hp (x : X) : 0<b x := hk.trans_le (clippedCandidate_bounds π hε a x).2.1
  have hLogM : Measurable (fun x=> -Real.log (b x)) :=
    (Real.measurable_log.comp (clippedCandidate_measurable π ε a)).neg
  have hLog0 (x : X) : 0≤-Real.log (b x) :=
    neg_nonneg.mpr (Real.log_nonpos (hp x).le (clippedCandidate_bounds π hε a x).2.2)
  have hLogI : Integrable (fun x=> -Real.log (b x)) π := by
    apply Integrable.of_bound hLogM.aestronglyMeasurable (-Real.log k)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hLog0 x),neg_le_neg_iff]
      exact Real.log_le_log hk (clippedCandidate_bounds π hε a x).2.1
  have hCompare : ∀ᵐ x ∂π, regularizedLogLoss ε (a x)-Real.log (1+ε)≤-Real.log (b x) := by
    filter_upwards [entropyUnitRepresentative_ae π a ha] with x hx
    rw [← hx]
    unfold regularizedLogLoss
    have h : Real.log (b x) ≤ Real.log (entropyUnitRepresentative π a x+ε) :=
      Real.log_le_log (hp x) (min_le_right _ _)
    linarith
  have hi := (regularizedLogLoss_integrable π hε ha).sub (integrable_const (Real.log (1+ε)))
  have hI := integral_mono_ae hi hLogI hCompare
  simp only [Pi.sub_apply] at hI
  rw [integral_sub (regularizedLogLoss_integrable π hε ha) (integrable_const _),integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hI
  change ENNReal.ofReal (regularizedLogIntegral π ε a-Real.log (1+ε)) ≤ functionEntropy π b
  refine (ENNReal.ofReal_le_ofReal hI).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hLogI (Eventually.of_forall hLog0)]
  unfold functionEntropy
  apply lintegral_congr
  intro x
  simp only [extendedLogLoss,ite_eq_left (hp x)]

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.regularizedMin_clipped_certificate
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.clippedCandidate_entropy_ge
