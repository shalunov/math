import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.SetTheory.Cardinal.Continuum

/-! §11.9.8, final paragraph. Coordinate bits and singularity of translated joinings.
We keep the Borel structure of the topological square as an explicit parameter.
Only one coordinate's null exception is needed for any given pair of translations. -/

open MeasureTheory Set Cardinal
namespace DP45

universe u
variable {H I : Type u}

/-- Pullback of the i-th bit cylinder under translation in the fair-coin cube. -/
theorem translate_bit_preimage (t : I → Bool) (i : I) :
    (fun u : I → Bool => fun j => u j ^^ t j) ⁻¹' {u | u i = true} =
      if t i then {u : I → Bool | u i = true}ᶜ else {u : I → Bool | u i = true} := by
  ext u
  cases ht : t i <;> cases hu : u i <;> simp [ht, hu]

variable [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (H × H)] [BorelSpace (H × H)]

/-- When the joining operator sends the indicator of A to the indicator of E,
the two indicators on the respective coordinates agree almost everywhere. -/
theorem joining_indicator_ae {μ : Measure H} [IsFiniteMeasure μ]
    {Λ : Measure (H × H)} [IsFiniteMeasure Λ] (hsnd : Λ.map Prod.snd = μ)
    {A E : Set H} (hA : MeasurableSet A) (hE : MeasurableSet E)
    {f : H → ℝ} (hf : f =ᵐ[μ] E.indicator (fun _ => (1 : ℝ)))
    (hrect : ∀ B : Set H, MeasurableSet B →
      Λ.real (A ×ˢ B) = ∫ y in B, f y ∂μ) :
    (Prod.fst ⁻¹' A : Set (H × H)) =ᵐ[Λ] Prod.snd ⁻¹' E := by
  have rect (B : Set H) (hB : MeasurableSet B) : Λ (A ×ˢ B) = μ (B ∩ E) := by
    have hr := hrect B hB
    rw [integral_congr_ae (ae_restrict_of_ae hf), setIntegral_indicator hE,
      setIntegral_const, smul_eq_mul, mul_one] at hr
    rw [← ofReal_measureReal (measure_ne_top Λ _), ← ofReal_measureReal (measure_ne_top μ _), hr]
  have hsub : (Prod.fst ⁻¹' A : Set (H × H)) ≤ᵐ[Λ] Prod.snd ⁻¹' E := by
    rw [ae_le_set]
    change Λ (A ×ˢ Eᶜ) = 0
    rw [rect Eᶜ hE.compl, compl_inter_self, measure_empty]
  refine ae_eq_of_ae_subset_of_measure_ge hsub ?_
    (continuous_fst.measurable hA).nullMeasurableSet (measure_ne_top Λ _)
  have hfst : Λ (Prod.fst ⁻¹' A) = μ E := by
    simpa only [prod_univ, univ_inter] using rect univ MeasurableSet.univ
  rw [hfst, ← Measure.map_apply continuous_snd.measurable hE, hsnd]

/-- For a single coordinate the translated indicator gives the printed mod-two identity. -/
theorem joining_coordinate_ae {μ : Measure H} [IsFiniteMeasure μ]
    {Λ : Measure (H × H)} [IsFiniteMeasure Λ] (hsnd : Λ.map Prod.snd = μ)
    {b : H → Bool} (hb : Measurable b) (d : Bool) {f : H → ℝ}
    (hf : f =ᵐ[μ] {y | (b y ^^ d) = true}.indicator (fun _ => (1 : ℝ)))
    (hrect : ∀ B : Set H, MeasurableSet B →
      Λ.real ({x | b x = true} ×ˢ B) = ∫ y in B, f y ∂μ) :
    ∀ᵐ p ∂Λ, b p.2 = (b p.1 ^^ d) := by
  have hA : MeasurableSet {x | b x = true} := measurableSet_eq.preimage hb
  have hE : MeasurableSet {y | (b y ^^ d) = true} :=
    measurableSet_eq.preimage ((measurable_of_countable (fun x : Bool => x ^^ d)).comp hb)
  filter_upwards [joining_indicator_ae hsnd hA hE hf hrect] with p hp
  change (b p.1 = true) = ((b p.2 ^^ d) = true) at hp
  cases d <;> cases h : b p.1 <;> cases k : b p.2 <;> simp_all

/-- Distinct translations give disjoint full Borel events. -/
theorem translated_joinings_singular (b : I → H → Bool) (hb : ∀ i, Measurable (b i))
    (Λ : (I → Bool) → Measure (H × H))
    (hbit : ∀ t i, ∀ᵐ p ∂Λ t, b i p.2 = (b i p.1 ^^ t i)) :
    Pairwise fun s t => Λ s ⟂ₘ Λ t := by
  intro s t hst
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
  let S : Set (H × H) := {p | b i p.2 = (b i p.1 ^^ t i)}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((hb i).comp continuous_snd.measurable)
    ((measurable_of_countable (fun x : Bool => x ^^ t i)).comp
      ((hb i).comp continuous_fst.measurable))
  refine ⟨S, hS, ?_, ae_iff.mp (hbit t i)⟩
  apply measure_mono_null _ (ae_iff.mp (hbit s i))
  intro p hp hs
  exact hi (Bool.xor_right_inj.mp (hs.symm.trans hp))

/-- The family of translated probability laws has the printed size under CH. -/
theorem translated_joinings_singular_card (hCH : Cardinal.continuum.{u} = ℵ₁) (hI : #I = ℵ₁)
    (b : I → H → Bool) (hb : ∀ i, Measurable (b i))
    (Λ : (I → Bool) → Measure (H × H)) (hprob : ∀ t, IsProbabilityMeasure (Λ t))
    (hbit : ∀ t i, ∀ᵐ p ∂Λ t, b i p.2 = (b i p.1 ^^ t i)) :
    (range Λ).Pairwise (fun μ ν => μ ⟂ₘ ν) ∧ #(range Λ) = 2 ^ 𝔠 := by
  have hsep := translated_joinings_singular b hb Λ hbit
  have hinj : Function.Injective Λ := by
    intro s t h
    by_contra hst
    have hself : Λ s ⟂ₘ Λ t := hsep hst
    rw [h] at hself
    let _ := hprob t
    exact (IsProbabilityMeasure.ne_zero (Λ t)) ((Measure.MutuallySingular.self_iff _).mp hself)
  constructor
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
    exact hsep (fun h => hne (congrArg Λ h))
  · rw [Cardinal.mk_range_eq Λ hinj, Cardinal.mk_arrow, Cardinal.mk_bool, hI, hCH]
    simp

#print axioms translate_bit_preimage
#print axioms joining_indicator_ae
#print axioms joining_coordinate_ae
#print axioms translated_joinings_singular
#print axioms translated_joinings_singular_card

end DP45
