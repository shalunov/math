import IU231Criterion

/-! Least-Supports.tex 514–556, ls:thm:resample. The two readings
have separate domains of quantification. Nontriviality and separation
occur only in the converses and corresponding erasure criteria. -/
open Set Filter Topology MeasureTheory Ordinal
open InvariantsUniversality.PrimeExtension
open scoped Classical Topology
namespace InvariantsUniversality.Resampling
universe u v

structure PrintedResampling231 (I : BitIdeal ℕ) (Γ : RankClass) (α : Ordinal.{0}) : Prop where
  category :
    ∀ (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)]
      (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (f : Bank X → Y) (F : Y → Y → Prop), BaireMap f → Observes I f F → Equivalence F →
      HasRank Γ α {p : Y × Y | F p.1 p.2} →
      ∃ K : BitIdeal ℕ, K.sets = J (residual (Pair X)) f F ∧ I.sets ⊆ K.sets ∧
        HasRank Γ α K.codes ∧ (K.sets = Set.univ ↔ OneClass (residual (Bank X)) f F)
  probability :
    ∀ (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)]
      (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
      (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
      (f : Bank X → Y) (F : Y → Y → Prop), NullMeasurable f (Measure.infinitePi μ) →
      Observes I f F → Equivalence F → HasRank Γ α {p : Y × Y | F p.1 p.2} →
      ∃ K : BitIdeal ℕ, K.sets = J (ae (pairLaw μ)) f F ∧ I.sets ⊆ K.sets ∧
        HasRank Γ α K.codes ∧ (K.sets = Set.univ ↔ OneClass (ae (Measure.infinitePi μ)) f F)
  realizeCategory :
    ∀ (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nontrivial (X i)]
      (K : BitIdeal ℕ), I.sets ⊆ K.sets → HasRank Γ α K.codes →
      Equivalence K.Rel ∧ HasRank Γ α {p : Cantor × Cantor | K.Rel p.1 p.2} ∧
      ∃ f : Bank X → Cantor, Measurable f ∧ Observes I f K.Rel ∧
        J (residual (Pair X)) f K.Rel = K.sets
  realizeProbability :
    ∀ (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)]
      (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)], Separated μ →
      ∀ K : BitIdeal ℕ, I.sets ⊆ K.sets → HasRank Γ α K.codes →
      Equivalence K.Rel ∧ HasRank Γ α {p : Cantor × Cantor | K.Rel p.1 p.2} ∧
      ∃ f : Bank X → Cantor, Measurable f ∧ Observes I f K.Rel ∧
        J (ae (pairLaw μ)) f K.Rel = K.sets
  fairCantor :
    ∀ K : BitIdeal ℕ, I.sets ⊆ K.sets → HasRank Γ α K.codes →
      Equivalence K.Rel ∧ HasRank Γ α {p : Cantor × Cantor | K.Rel p.1 p.2} ∧
      Continuous (id : Cantor → Cantor) ∧ Observes (X := fun _ => Bool) I id K.Rel ∧
      J (X := fun _ => Bool) (residual CantorPair) id K.Rel = K.sets ∧
      J (X := fun _ => Bool) (ae (JPCube.fairHaar.prod JPCube.fairHaar)) id K.Rel = K.sets
  eraseCategory :
    ∀ (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nontrivial (X i)],
      (∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (f : Bank X → Y) (F : Y → Y → Prop), BaireMap f → Observes I f F → Equivalence F →
        HasRank Γ α {p : Y × Y | F p.1 p.2} → OneClass (residual (Bank X)) f F) ↔
        NoProperExtension I Γ α
  eraseProbability :
    ∀ (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
      [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)]
      (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)], Separated μ →
      ((∀ (Y : Type v) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
        (f : Bank X → Y) (F : Y → Y → Prop), NullMeasurable f (Measure.infinitePi μ) →
        Observes I f F → Equivalence F → HasRank Γ α {p : Y × Y | F p.1 p.2} →
        OneClass (ae (Measure.infinitePi μ)) f F) ↔ NoProperExtension I Γ α)

/-- Theorem 2.3.1. The proof also works without properness of I
and without truncating the public additive hierarchy in α. -/
theorem printed_exact_range_of_resampling_2_3_1 (I : BitIdeal ℕ) (_proper : I.Proper)
    (fin : I.ContainsFinite) (α : Ordinal.{0}) (_pos : 1 ≤ α) (_cnt : α < ω₁) (Γ : RankClass) :
    PrintedResampling231.{u,v} I Γ α where
  category := by
    intro X _ _ _ _ _ Y _ _ _ _ f F
    exact category_forward fin
  probability := by
    intro X _ _ _ _ _ μ _ Y _ _ _ _ f F
    exact probability_forward μ fin
  realizeCategory := by
    intro X _ _ _ _ _ K
    exact category_converse X fin
  realizeProbability := by
    intro X _ _ _ _ _ μ _ sep K
    exact probability_converse μ sep
  fairCantor := fun _ => fair_joint_identity fin
  eraseCategory := by
    intro X _ _ _ _ _
    exact category_criterion X fin
  eraseProbability := by
    intro X _ _ _ _ _ μ _ sep
    exact probability_criterion μ fin sep

#print PrintedResampling231
#check printed_exact_range_of_resampling_2_3_1
#print axioms printed_exact_range_of_resampling_2_3_1

end InvariantsUniversality.Resampling
