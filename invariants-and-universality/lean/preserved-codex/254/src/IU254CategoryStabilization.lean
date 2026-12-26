import Mathlib.Basic.Countable.Small
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Bases

open Set Filter TopologicalSpace

namespace InvariantsUniversality.LeastSupports.IdealField

variable {D ι : Type*} [TopologicalSpace D] [SecondCountableTopology D]
    [MeasurableSpace D] [BorelSpace D] [Countable ι]

/-- For each test and each basic open set, record one countable rank
at which the test fails to hold generically there, if such a rank
exists. The supremum of these records works for all tests. -/
theorem stabilize_countable_tests (T : ι → Ordinal.{0} → Set D)
    (hmeas : ∀ i a, (Iio a).Countable → MeasurableSet (T i a))
    (hanti : ∀ i, Antitone (T i)) :
    ∃ a : Ordinal.{0}, (Iio a).Countable ∧
      ∀ i b, (Iio b).Countable → a ≤ b → T i a =ᶠ[residual D] T i b := by
  classical
  let J := {p : ι × ↥(countableBasis D) // ∃ b : Ordinal.{0}, (Iio b).Countable ∧
    ¬ ∀ᶠ d in residual D, d ∈ p.2.val → d ∈ T p.1 b}
  choose f hf hfail using fun j : J => j.property
  let a := ⨆ j : J, f j
  have ha : (Iio a).Countable := by
    apply (countable_iUnion (fun j : J => hf j)).mono
    intro x hx
    obtain ⟨j,hj⟩ := Ordinal.lt_iSup_iff.1 (show x < ⨆ j : J, f j from hx)
    exact mem_iUnion.2 ⟨j,hj⟩
  refine ⟨a,ha,?_⟩
  intro i b hb hab
  obtain ⟨U,ho,he⟩ := (hmeas i a ha).residualEq_isOpen
  have hmem := eventuallyEqSet_iff.1 he
  have hbasic : ∀ᶠ d in residual D, ∀ V : ↥(countableBasis D),
      V.val ⊆ U → d ∈ V.val → d ∈ T i b := by
    apply eventually_countable_forall.2
    intro V
    by_cases hv : V.val ⊆ U
    · have hV : ∀ᶠ d in residual D, d ∈ V.val → d ∈ T i b := by
        by_contra hn
        let j : J := ⟨(i,V),b,hb,hn⟩
        have hj : f j ≤ a := Ordinal.le_iSup f j
        apply hfail j
        exact hmem.mono fun _ hd hdV => hanti i hj (hd.2 (hv hdV))
      exact hV.mono fun _ hd _ => hd
    · exact Eventually.of_forall fun _ h => (hv h).elim
  apply eventuallyEqSet_iff.2
  refine (hmem.and hbasic).mono ?_
  intro d hd
  refine ⟨?_,fun h => hanti i hab h⟩
  intro h
  obtain ⟨V,hV,hdV,hVU⟩ :=
    (isBasis_countableBasis D).exists_subset_of_mem_open (hd.1.1 h) ho
  exact hd.2 ⟨V,hV⟩ hVU hdV

/-- Choose a nonmeager test at the common stabilization rank.
Its open representative works generically at each countable rank. -/
theorem choose_stable_test (T : ι → Ordinal.{0} → Set D)
    (hmeas : ∀ i a, (Iio a).Countable → MeasurableSet (T i a))
    (hanti : ∀ i, Antitone (T i))
    (hpos : ∀ a, (Iio a).Countable → ∃ i, ¬ IsMeagre (T i a)) :
    ∃ i, ∃ U : Set D, IsOpen U ∧ U.Nonempty ∧
      ∀ a, (Iio a).Countable → ∀ᶠ d in residual D, d ∈ U → d ∈ T i a := by
  obtain ⟨a,ha,hstable⟩ := stabilize_countable_tests T hmeas hanti
  obtain ⟨i,hi⟩ := hpos a ha
  obtain ⟨U,ho,he⟩ := (hmeas i a ha).residualEq_isOpen
  have hmem := eventuallyEqSet_iff.1 he
  refine ⟨i,U,ho,?_,?_⟩
  · by_contra hn
    apply hi
    change ∀ᶠ d in residual D, d ∉ T i a
    exact hmem.mono fun d hd h => hn ⟨d,hd.1 h⟩
  · intro b hb
    rcases le_total b a with hba | hab
    · exact hmem.mono fun _ hd hu => hanti i hba (hd.2 hu)
    · have heq := eventuallyEqSet_iff.1 (hstable i b hb hab)
      exact (hmem.and heq).mono fun _ hd hu => hd.2.1 (hd.1.2 hu)

#print axioms stabilize_countable_tests
#print axioms choose_stable_test

end InvariantsUniversality.LeastSupports.IdealField
