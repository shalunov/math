module
public import IUPrintedEntropyRegularizedDirectionStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology Classical
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

omit [IsProbabilityMeasure π] in
def entropyUnitRepresentative (a : EntropyL1 π) (x : X) : ℝ :=
  max 0 (min 1 ((Lp.aestronglyMeasurable a).mk (a : X→ℝ) x))

omit [IsProbabilityMeasure π] in
theorem entropyUnitRepresentative_measurable (a : EntropyL1 π) :
    Measurable (entropyUnitRepresentative π a) := by
  apply measurable_const.max (measurable_const.min _)
  exact (Lp.aestronglyMeasurable a).stronglyMeasurable_mk.measurable

omit [IsProbabilityMeasure π] in
theorem entropyUnitRepresentative_bounds (a : EntropyL1 π) (x : X) :
    0≤entropyUnitRepresentative π a x ∧ entropyUnitRepresentative π a x≤1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem entropyUnitRepresentative_ae (a : EntropyL1 π) (ha : a∈entropyUnitInterval π) :
    entropyUnitRepresentative π a =ᵐ[π] (a : X→ℝ) := by
  filter_upwards [(entropyUnitInterval_iff π a).mp ha,(Lp.aestronglyMeasurable a).ae_eq_mk]
    with x hx he
  unfold entropyUnitRepresentative
  rw [← he,min_eq_right hx.2,max_eq_right hx.1]

def IsReciprocalCertificate (I : Set {s : Set X // MeasurableSet s}) (b : X→ℝ) : Prop :=
  Measurable b ∧ (∀ x, 0<b x ∧ b x≤1) ∧
    ∀ J∈I, ∫⁻ x in J.val, ENNReal.ofReal ((b x)⁻¹) ∂π ≤ 1

omit [IsProbabilityMeasure π] in
def functionEntropy (b : X→ℝ) : ℝ≥0∞ :=
  ∫⁻ x, extendedLogLoss (b x) ∂π

def clippedReciprocalCandidate (ε : ℝ) (a : EntropyL1 π) (x : X) : ℝ :=
  min 1 (entropyUnitRepresentative π a x+ε)

theorem regularizedMin_inverse_set_upper {ε : ℝ} (hε : 0<ε)
    {I : Set {s : Set X // MeasurableSet s}} {a : EntropyL1 π}
    (ha : a∈entropyClosedHull π I)
    (hMin : ∀ c∈entropyClosedHull π I, regularizedLogIntegral π ε a ≤ regularizedLogIntegral π ε c)
    {J : {s : Set X // MeasurableSet s}} (hJ : J∈I) :
    ∫ x in J.val, (entropyUnitRepresentative π a x+ε)⁻¹ ∂π ≤ (1+ε)⁻¹ := by
  let A := entropyUnitRepresentative π a
  let b := entropyIndicator π J
  have hb : b∈entropyClosedHull π I :=
    subset_closure ((subset_convexHull ℝ _) (mem_image_of_mem _ hJ))
  let g (x : X) := (A x+ε)⁻¹
  let h (x : X) := (A x)/(A x+ε)
  have hAm : Measurable A := entropyUnitRepresentative_measurable π a
  have hA0 (x : X) : 0≤A x := (entropyUnitRepresentative_bounds π a x).1
  have hA1 (x : X) : A x≤1 := (entropyUnitRepresentative_bounds π a x).2
  have hg0 (x : X) : 0≤g x := inv_nonneg.mpr (by linarith [hA0 x])
  have hgB (x : X) : g x≤ε⁻¹ := by
    change (A x+ε)⁻¹ ≤ ε⁻¹
    rw [← one_div,← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hε (by linarith [hA0 x])
  have hh0 (x : X) : 0≤h x := div_nonneg (hA0 x) (by linarith [hA0 x])
  have hhB (x : X) : h x≤(1+ε)⁻¹ := by
    change A x/(A x+ε) ≤ (1+ε)⁻¹
    rw [← one_div]
    apply (div_le_div_iff₀ (by linarith [hA0 x]) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right (hA1 x) hε.le]
  have hgM : Measurable g := (hAm.add_const ε).inv
  have hhM : Measurable h := hAm.div (hAm.add_const ε)
  have hgI : Integrable g π := Integrable.of_bound hgM.aestronglyMeasurable ε⁻¹
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hg0 x)]; exact hgB x)
  have hhI : Integrable h π := Integrable.of_bound hhM.aestronglyMeasurable (1+ε)⁻¹
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hh0 x)]; exact hhB x)
  have he : entropyDirection π (ε:=ε) a b =ᵐ[π] fun x => J.val.indicator g x-h x := by
    filter_upwards [entropyUnitRepresentative_ae π a (entropyClosedHull_subset_unit π I ha),
      entropyIndicator_read π J] with x hAeq hB
    change (b x-a x)/(a x+ε) = _
    rw [← hAeq,hB,sub_div]
    have heq : J.val.indicator (fun _=> (1:ℝ)) x/(A x+ε) = J.val.indicator g x := by
      by_cases hIn : x∈J.val <;> simp [hIn,g,one_div]
    rw [heq]
  have hDir := regularizedMin_direction_nonpositive π hε ha hb hMin
  rw [integral_congr_ae he,integral_sub (hgI.indicator J.property) hhI,
    integral_indicator J.property] at hDir
  change ∫ x in J.val, g x ∂π ≤ _
  refine (sub_nonpos.mp hDir).trans ?_
  have hI := integral_mono hhI (integrable_const (μ:=π) ((1+ε:ℝ)⁻¹)) hhB
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] using hI

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.regularizedMin_inverse_set_upper
