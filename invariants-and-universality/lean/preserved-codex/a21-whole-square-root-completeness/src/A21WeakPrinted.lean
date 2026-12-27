import A21WeakTagAuto

open Set Filter MeasureTheory Function
open scoped ENNReal Topology symmDiff
noncomputable section
namespace A21Weak

variable {X Z : Type*} [MeasurableSpace X]

def printedTag : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)

def printedFibres (T : X ≃ X) (j : Fin 4) : X ≃ X :=
  if j = 1 then T else if j = 3 then T.symm else Equiv.refl X

theorem printed_fibres_preserving {μ : Measure X} {T : X ≃ X}
    (hT : MeasurePreserving T μ μ) (hI : MeasurePreserving T.symm μ μ)
    (j : Fin 4) : MeasurePreserving (printedFibres T j) μ μ := by
  unfold printedFibres
  split
  · exact hT
  · split
    · exact hI
    · exact MeasurePreserving.id μ

theorem printed_fibres_symm_preserving {μ : Measure X} {T : X ≃ X}
    (hT : MeasurePreserving T μ μ) (hI : MeasurePreserving T.symm μ μ)
    (j : Fin 4) : MeasurePreserving (printedFibres T j).symm μ μ := by
  unfold printedFibres
  split
  · exact hI
  · split
    · exact hT
    · exact MeasurePreserving.id μ

theorem printed_fibres_weak [TopologicalSpace Z] {μ : Measure X} (T : Z → X ≃ X)
    {z : Z} (A : Set X) (j : Fin 4)
    (hT : Tendsto (fun t => μ (((T t) ⁻¹' A) ∆ ((T z) ⁻¹' A))) (𝓝 z) (𝓝 0))
    (hI : Tendsto (fun t => μ (((T t).symm ⁻¹' A) ∆ ((T z).symm ⁻¹' A))) (𝓝 z) (𝓝 0)) :
    Tendsto (fun t => μ (((printedFibres (T t) j) ⁻¹' A) ∆
       ((printedFibres (T z) j) ⁻¹' A))) (𝓝 z) (𝓝 0) := by
  by_cases h1 : j = 1
  · simpa [printedFibres, h1] using hT
  · by_cases h3 : j = 3
    · subst j
      have hz : (3 : Fin 4) ≠ 1 := by decide
      simpa [printedFibres, hz] using hI
    · simp [printedFibres, h1, h3]

theorem printed_tower_weak_to_lebesgue [TopologicalSpace Z] [MetricSpace X]
    [OpensMeasurableSpace X] [StandardBorelSpace X] [StandardBorelSpace (Fin 4 × X)]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [Measure.InnerRegularCompactLTTop μ] (T : Z → X ≃ X)
    (hT : ∀ z, MeasurePreserving (T z) μ μ) (hI : ∀ z, MeasurePreserving (T z).symm μ μ)
    (hU : ∀ z r, 0 < r → ∀ᶠ t in 𝓝 z, ∀ x, dist (T t x) (T z x) ≤ r)
    (hV : ∀ z r, 0 < r → ∀ᶠ t in 𝓝 z, ∀ x, dist ((T t).symm x) ((T z).symm x) ≤ r) :
    ∃ e q, ∃ (he : MeasurePreserving e (law μ) intervalVol)
      (hq : MeasurePreserving q intervalVol (law μ))
      (heq : LeftInverse e q) (hqe : (fun x => q (e x)) =ᵐ[law μ] id),
      @Continuous Z (AeAut intervalVol) inferInstance (weakTopology intervalVol)
        (fun z => Quotient.mk _ ((tagAuto μ printedTag (printedFibres (T z))
          (printed_fibres_preserving (hT z) (hI z))
          (printed_fibres_symm_preserving (hT z) (hI z))).transported e q he hq heq hqe)) := by
  obtain ⟨e,q,he,hq,heq,hqe⟩ := fixed_tagged_carrier_iso μ
  refine ⟨e,q,he,hq,heq,hqe, transported_tag_map_continuous printedTag
    (fun z => printedFibres (T z)) (fun z => printed_fibres_preserving (hT z) (hI z))
    (fun z => printed_fibres_symm_preserving (hT z) (hI z)) ?_ e q he hq heq hqe⟩
  intro z j A
  exact printed_fibres_weak T A.1 j
    (tendsto_weak_error hT (hT z) (hU z) A.2)
    (tendsto_weak_error hI (hI z) (hV z) A.2)

end A21Weak

