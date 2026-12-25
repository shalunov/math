import IU231IdealReadings
import IU231DifferenceRank
import IU231MeasureZeroOne
import IU231MeasureOpen
import IU231MeasureRank
import IU231CategoryRank

/-! Least-Supports.tex 539–543, 574–608. Pointwise finite-change
invariance is proved for f. The Borel version only calculates the
positive-section ranks of the auxiliary additive sets. -/
open Set Filter Topology MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical Topology ENNReal

namespace InvariantsUniversality.Resampling

variable {X : ℕ → Type*} {Y : Type*} {I : BitIdeal ℕ} {f : Bank X → Y}
    {F : Y → Y → Prop} {Γ : RankClass} {α : Ordinal.{0}}
    [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem probability_positive_rank (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (hf : NullMeasurable f (Measure.infinitePi μ)) (C : Set (Y × Y)) (hC : PrimeSigma α C) :
    PrimeSigma α {a | ∃ᶠ p in ae (pairLaw μ), readPair f a p ∈ C} := by
  obtain ⟨g,mg,eq⟩ := hf.aemeasurable
  rw [positive_version (L := ae (pairLaw μ)) (measure_tendsto measurePreserving_fst)
    (fun b => measure_tendsto (preserving_splice μ b)) eq C]
  let ν (a : Cantor) := (pairLaw μ).map (readPair g a)
  let _ : ∀ a, IsProbabilityMeasure (ν a) := fun a =>
    (Measure.isProbabilityMeasure_map_iff (measurable_read mg a).aemeasurable).mpr inferInstance
  have he : {a | ∃ᶠ p in ae (pairLaw μ), readPair g a p ∈ C} =
      {a | 0 < (ν a).real C} := by
    ext a
    change (¬ (readPair g a ⁻¹' C)ᶜ ∈ ae (pairLaw μ)) ↔ 0 < (ν a).real C
    rw [mem_ae_iff,compl_compl,measureReal_def,ENNReal.toReal_pos_iff,
      Measure.map_apply (measurable_read mg a) hC.measurableSet]
    exact ⟨fun h => ⟨pos_iff_ne_zero.mpr h,measure_lt_top _ _⟩,fun h => h.1.ne'⟩
  rw [he]
  exact laws_more_rank ν (measure_open μ mg) hC 0

theorem probability_forward (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (fin : I.ContainsFinite) (hf : NullMeasurable f (Measure.infinitePi μ))
    (obs : Observes I f F) (hF : Equivalence F) (rF : HasRank Γ α {p : Y × Y | F p.1 p.2}) :
    ∃ K : BitIdeal ℕ, K.sets = J (ae (pairLaw μ)) f F ∧ I.sets ⊆ K.sets ∧
      HasRank Γ α K.codes ∧ (K.sets = univ ↔ OneClass (ae (Measure.infinitePi μ)) f F) := by
  obtain ⟨K,e,sub,iffK⟩ := probability_ideal μ hf obs hF rF.measurableSet
  refine ⟨K,e,sub,?_,iffK⟩
  rw [BitIdeal.codes,e]
  apply rank_of_zero_one_sections (ae (pairLaw μ)) (readPair f) rF (probability_positive_rank μ hf)
  intro a
  rcases measure_pair_zero_one μ (completed_event μ hf rF.measurableSet (bitsSupport a))
      (finite_invariance fin obs hF _) with hn | hy
  · right
    change (event f F (bitsSupport a))ᶜ ∈ ae (pairLaw μ)
    rwa [mem_ae_iff, compl_compl]
  · exact Or.inl (mem_ae_iff.mpr hy)

variable [∀ i, Nonempty (X i)]

theorem category_forward (fin : I.ContainsFinite) (hf : BaireMap f)
    (obs : Observes I f F) (hF : Equivalence F) (rF : HasRank Γ α {p : Y × Y | F p.1 p.2}) :
    ∃ K : BitIdeal ℕ, K.sets = J (residual (Pair X)) f F ∧ I.sets ⊆ K.sets ∧
      HasRank Γ α K.codes ∧ (K.sets = univ ↔ OneClass (residual (Bank X)) f F) := by
  obtain ⟨K,e,sub,iffK⟩ := category_ideal hf obs hF rF.measurableSet
  refine ⟨K,e,sub,?_,iffK⟩
  rw [BitIdeal.codes,e]
  let _ : NeBot (residual (Pair X)) := by
    refine ⟨fun h => ?_⟩
    have m : (∅ : Set (Pair X)) ∈ residual _ := by rw [h]; exact mem_bot
    exact not_nonempty_empty (dense_of_mem_residual m).nonempty
  apply rank_of_zero_one_sections (residual (Pair X)) (readPair f) rF
  · intro C hC
    obtain ⟨g,mg,eq⟩ := hf.version
    rw [positive_version (L := residual (Pair X))
      (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst)
      (fun a => tendsto_residual_of_isOpenMap (continuous_splice a) (isOpenMap_splice a)) eq C]
    exact category_rank_sigma mg C hC
  · intro a
    exact (category_pair_zero_one (baire_event hf rF.measurableSet (bitsSupport a))
      (finite_invariance fin obs hF _)).symm

#check probability_forward
#check category_forward
#print axioms probability_positive_rank
#print axioms probability_forward
#print axioms category_forward

end InvariantsUniversality.Resampling
