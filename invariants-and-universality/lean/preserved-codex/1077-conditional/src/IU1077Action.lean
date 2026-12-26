import IU1077Kernel
import IU1077Paradox
import IU1077Adjustment
import IU1077Borel

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Function MeasureTheory Subgroup Set Filter InvariantsUniversality.RankCut

variable {J D : Type} [Group J] [Group D] [Infinite J] [IsSimpleGroup J]
    [Group.FG J] [Group.FG D] [Infinite D] [IsSimpleGroup D]
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction (Witness J D) X] [MeasurableConstSMul (Witness J D) X]

/-- Specific to the restricted wreath group and the shift of D × F₂.
The target group of the cocycle is the actual normalizer quotient. -/
theorem action_obstruction (hj : QuasiFinite J) (hd : QuasiFinite D)
    (f : Tape D → X) (hf : admissible J D f) :
    ∃ (F : Subgroup (J × D)) (c : Cocycle (Probe D) (Q F)),
      ∀ (ρ : Probe D →* Q F) (t : Tape D → Q F), ¬ Untwists c ρ t := by
  obtain ⟨F,c,hc⟩ := after_adjustment hj hd f hf
  refine ⟨F,c,?_⟩
  intro ρ t ht
  obtain ⟨u,mu,cu,hu⟩ := hc ρ t ht
  obtain ⟨e,he,h1,hk⟩ := free_in_kernel hj hd ρ
  have := countable_fg D
  have : Countable (Witness J D) := witness_countable
  let A := (witnessMap J D).ker
  have : MeasurableConstSMul A X := ⟨fun a =>
    MeasurableConstSMul.measurable_const_smul a.val⟩
  apply no_averaged_target (kernel_averages J D) e he h1 u mu cu
  intro v
  filter_upwards [hu (e v) (hk v)] with x hx
  obtain ⟨w,hw,hw'⟩ := hx
  exact ⟨⟨w,hw⟩,hw'⟩

/-- The hypothesis here is an alleged universal action, with homomorphisms
quantified over *all* countable Borel equivalence relations. -/
theorem universal_action_cocycle (hj : QuasiFinite J) (hd : QuasiFinite D)
    (univ : ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] (E : Setoid Y),
      BorelRel E → (∀ y, {z | E y z}.Countable) →
      ∃ f : Y → X, Measurable f ∧ (∀ x, {y | f y = x}.Countable) ∧
        ∀ y z, E y z → MulAction.orbitRel (Witness J D) X (f y) (f z)) :
    ∃ (F : Subgroup (J × D)) (c : Cocycle (Probe D) (Q F)),
      ∀ (ρ : Probe D →* Q F) (t : Tape D → Q F), ¬ Untwists c ρ t := by
  have := countable_fg D
  obtain ⟨f,hf⟩ := probe_test univ
  exact action_obstruction hj hd f hf

end
end IU1077
