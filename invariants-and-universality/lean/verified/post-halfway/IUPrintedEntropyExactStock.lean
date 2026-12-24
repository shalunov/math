module
public import IUPrintedEntropyWordRateLowerStock
public import IUPrintedEntropyWordRateUpperStock

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Classical Topology
open Filter MeasureTheory Set
noncomputable section

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

/-- The complete printed statement. No separability, countable generation, or
standard Borel assumption on the original probability space is made. -/
theorem printed_entropy_of_measurable_set_system
    {I : Set (EntropyAllowed X)} (hI : I.Nonempty) {η : ℝ} (hη : 0<η) (hη1 : η<1) :
    Tendsto (wordCoverRate π I η) atTop (𝓝 (entropyValue π I)) ∧
    (∃ a∈entropyClosedHull π I, entropyLogIntegral π a=entropyValue π I) ∧
    (∀ a∈entropyClosedHull π I, entropyValue π I≤entropyLogIntegral π a) ∧
    countableEntropyInf π I=entropyValue π I ∧ fullEntropyInf π I=entropyValue π I ∧
    certificateSup π I=entropyValue π I ∧
    (entropyValue π I≠∞ →
      ∃ a∈entropyClosedHull π I, entropyLogIntegral π a=entropyValue π I ∧
        (∀ a'∈entropyClosedHull π I, entropyLogIntegral π a'=entropyValue π I → a'=a) ∧
        ∃ b : X→ℝ, IsReciprocalCertificate π I b ∧
          b=ᵐ[π] (a : X→ℝ) ∧ functionEntropy π b=certificateSup π I) ∧
    (∀ {n : ℕ} (J : Fin n→EntropyAllowed X), (∀ i,J i∈I) →
      (∀ᵐ x ∂π, ∃ i,x∈(J i).val) →
      entropyValue π I≠∞ ∧ finiteEntropyInf π I=entropyValue π I) := by
  obtain ⟨hc,hf,hK⟩ := entropy_all_variational_values π hI
  have hL : entropyValue π I ≤ liminf (wordCoverRate π I η) atTop :=
    hK.symm.trans_le (certificateSup_le_rate_liminf π (I:=I) hη1)
  have hU : limsup (wordCoverRate π I η) atTop ≤ entropyValue π I :=
    (rate_limsup_le_countableInf π (I:=I) hη hη1).trans_eq hc
  refine ⟨tendsto_of_le_liminf_of_limsup_le hL hU,entropyValue_min_attained π hI,
    fun _ ha=>entropyValue_lower π ha,hc,hf,hK,?_,?_⟩
  · intro hFinite
    obtain ⟨a,ha,hValue,hb,hbV⟩ := finiteMin_actual_reciprocal_certificate π hI hFinite
    obtain ⟨a',ha',hu⟩ := entropyValue_finite_attained_unique π hI hFinite
    refine ⟨a,ha,hValue,?_,positiveEntropyRepresentative π a,hb,
       positiveEntropyRepresentative_ae π (entropyClosedHull_subset_unit π I ha)
         (hValue.trans_ne hFinite),hbV.trans hK.symm⟩
    intro a₀ ha₀ he₀
    exact (hu a₀ ⟨ha₀,he₀⟩).trans (hu a ⟨ha,hValue⟩).symm
  · intro n J hJ hCover
    exact finiteEntropyInf_eq_value_of_cover π hI J hJ hCover

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.printed_entropy_of_measurable_set_system
