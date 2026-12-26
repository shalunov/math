import IU254CategoryStabilization
import IU254DigitChoice
import IU254TargetRefinement
import Mathlib.Topology.Baire.Lemmas

open Set Function Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

universe v

/-- Preserve the same finite patch roster and participating columns.
The premise is the nonmeager success after doubling at L1293. The
result gives a single choice for all countable ranks, with a separate
genericity assertion at each rank. -/
theorem stable_patch_refinement {X Y ι κ : Type*} {D : Type v}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace D] [BaireSpace D] [SecondCountableTopology D]
    [MeasurableSpace D] [BorelSpace D] [StandardBorelSpace D] [Finite κ] [Finite ι]
    {J : X → Set (Set Y)} (hJ : SigmaIdealField J) (hB : BorelPositivity.{v} J)
    {base : D → X} (hb : Measurable base) {W : Set ((X × Y) × Witness)}
    {cols : D → ι → X} (hcols : ∀ i, Measurable (fun d => cols d i))
    {S : κ → Finset ι} {U : κ → Set Y} {p : κ → ι → Word} (hU : ∀ j, IsOpen (U j))
    {A : Set D} (hA : IsOpen A)
    (hpos : ∀ a : Ordinal.{0}, (Iio a).Countable →
      ¬ IsMeagre (A ∩ patchTest J base W cols S U p a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : κ → Set Y) (f : κ → ι → ℕ) (O : Set D),
      (∀ j, IsOpen (T j) ∧ closure (T j) ⊆ U j ∧ ∀ y ∈ T j, ∀ z ∈ T j, dist y z < ε) ∧
      IsOpen O ∧ O.Nonempty ∧ O ⊆ A ∧
      ∀ a : Ordinal.{0}, (Iio a).Countable → ∀ᶠ d in residual D,
        d ∈ O → d ∈ patchTest J base W cols S T (fun j i => child (p j i) (f j i)) a := by
  choose V hV hcover using fun j => target_refinement (hU j) hε
  let F (c : κ → DigitChoice ι) (a : Ordinal.{0}) :=
    A ∩ patchTest J base W cols S (refinedTargets V c) (refinedWords p c) a
  have hmeas (c : κ → DigitChoice ι) (a : Ordinal.{0}) (ha : (Iio a).Countable) :
      MeasurableSet (F c a) :=
    hA.measurableSet.inter (measurableSet_patchTest hB hb W S (refinedWords p c)
      hcols (fun j => (hV j (c j).1).1.measurableSet) a ha)
  have hanti (c : κ → DigitChoice ι) : Antitone (F c) :=
    fun _ _ h => inter_subset_inter_right _ (patchTest_anti hJ base W cols S _ _ h)
  have hn (a : Ordinal.{0}) (ha : (Iio a).Countable) : ∃ c, ¬ IsMeagre (F c a) := by
    have hs : (Iio (Order.succ a)).Countable := by
      rw [Order.Iio_succ_eq_insert]
      exact ha.insert _
    exact nonmeagre_digits hJ hcover (hpos _ hs)
  obtain ⟨c,O,ho,hne,hgen⟩ := choose_stable_test F hmeas hanti hn
  refine ⟨refinedTargets V c,fun j => (c j).2,O ∩ A,fun j => hV j (c j).1,
    ho.inter hA,?_,inter_subset_right,?_⟩
  · by_contra he
    apply not_isMeagre_of_isOpen ho hne
    have h0 : (Iio (0 : Ordinal.{0})).Countable := by simp
    exact (hgen 0 h0).mono fun d hd hdO => he ⟨d,hdO,(hd hdO).1⟩
  · intro a ha
    exact (hgen a ha).mono fun _ hd h => (hd h.1).2

#print axioms stable_patch_refinement

end InvariantsUniversality.LeastSupports.IdealField
