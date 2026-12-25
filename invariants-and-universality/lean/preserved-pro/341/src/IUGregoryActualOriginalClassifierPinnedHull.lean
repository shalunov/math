import IUGregoryActualOriginalClassifierPotentialPin
import IUGregoryActualLiteralBorelHullReflection
import IUGregoryActualBorelHullSentenceGroundValue
import IUGregoryStrictActualROIndependentProduct

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost
open scoped Classical

/-- The printed reduction uses this one literal reflected hull sentence.
Every actual classifier range is a model and every original model of
the sentence is countable. The input is only the actual analytic Γ
model-set receipt and the original collapse pin on this classifier. -/
theorem original_classifier_has_printed_borel_hull_sentence
    (L : BorelReadBank) (cH : EnumerationTest)
    (e : ℕ → ForbiddenCylinder) (onto : Surjective e)
    (hinj : ∀ a,cH.eval a → Injective (L.read a))
    (pin : ∀ (S : Set Cantor) [Infinite S],
      BooleanCodeRangePinnedOn
        (actualPosetROIndependentProduct (CollapseCondition S) (CollapseCondition S))
        L {a | cH.eval a})
    (gamma : AnalyticSet (actualUncountableCommitmentModelSet
      (originalComparisonBank (originalClosedBank cH L)))) :
    ∃ b : EnumerationTest,
      (∀ a,cH.eval a →
        RawSatisfies (bitTape (Subtype.val : range (L.read a) → Cantor)) (borelHullSentence b)) ∧
      ∀ (D : Type) (R : RelationTape D),RawSatisfies R (borelHullSentence b) → Countable D := by
  have safe (S : Set Cantor) [Infinite S]
      (top : CollapseCondition.potentialProjectionValue (Subtype.val : S → Cantor)
        e (originalClosedBank cH L) = ⊤) : S.Countable :=
    actual_pinned_classifier_potential_ranges_countable cH L S
      (actualPosetROIndependentProduct (CollapseCondition S) (CollapseCondition S))
      (pin S) e onto top
  obtain ⟨b,contains,small⟩ := actual_literal_borel_hull_from_analytic_commitment_models
    (originalClosedBank cH L) e onto safe gamma
  refine ⟨b,?_,?_⟩
  · intro a ha
    let S := range (L.read a)
    let : Countable S := (countable_range (L.read a)).to_subtype
    let r := Equiv.ofInjective (L.read a) (hinj a ha)
    let : Infinite S := Infinite.of_injective r r.injective
    apply (actual_borelHullSentence_exact_ground_value b S).mpr
    refine CollapseCondition.ground_enumeration_Borel_code_top
      (Subtype.val : S→Cantor) Subtype.val_injective b ?_
    intro q iq rq
    have re : range (Subtype.val : S → Cantor) = S := by
      ext y
      exact ⟨fun ⟨x,h⟩ => h ▸ x.property,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
    exact contains q ((originalClosedBank_exact cH L q).mpr ⟨iq,a,ha,rq.trans re⟩)
  · intro D R h
    obtain ⟨infinite,inj,real⟩ := (borelHullSentence_exact R b).mp h
    let : Infinite D := infinite
    have read := (EnumerationTest.forceFormula_exact (unaryTapeRead R) b
      (Fin.elim0 : Fin 0→D)).mpr real
    exact countable_model_of_literal_borel_potential_bound b small (unaryTapeRead R) inj read

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.original_classifier_has_printed_borel_hull_sentence
