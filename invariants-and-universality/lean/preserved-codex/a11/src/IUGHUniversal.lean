import IUGHReduction
import IUIndex

/-! One complete Baire-space index used for a single jointly Borel family. -/
namespace IUA11
open Set MeasureTheory GH
set_option synthInstance.maxSize 4096

theorem single_family_of_forest (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    [Uncountable Y] {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {G : SimpleGraph X} [G.LocallyFinite] {K : Exhaust G}
    (h : Borels G K) (acyc : G.IsAcyclic) (bad : ¬ ∃ d, Dim G d) :
    ∃ (U : Set Par) (e : Y ≃ᵐ Par × X), ∃ C f,
      CompleteIndex U ∧ Reduction G U e C f := by
  obtain ⟨U,hu⟩ := exists_completeIndex
  let e : Y ≃ᵐ Par × X :=
    PolishSpace.measurableEquivOfNotCountable not_countable (forest_product_large acyc bad)
  obtain ⟨C,f,hr⟩ := forest_reduction_on h acyc bad hu.1 e
  exact ⟨U,e,C,f,hu,hr⟩

end IUA11
