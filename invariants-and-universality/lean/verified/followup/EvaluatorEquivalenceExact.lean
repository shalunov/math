module
public import EvalSingularOmissionExact
public import EvalJointRecodingExact

@[expose] public section
namespace InvariantsUniversality.RankPacking
open scoped Classical Cardinal Ordinal
open Set Cardinal Ordinal

theorem full_rectangle_of_small_presentation {δ : Cardinal.{0}} (hδ : ℵ₀ ≤ δ)
    (hQ : SmallPresentation δ (EvalCube δ)) (hK : ((2 : Cardinal.{0}) ^ δ).IsRegular) :
    FullRectangle δ := by
  intro S
  apply positive_square (EvalCube δ) (EvalCube δ) δ hδ (evalCube_card δ).le hQ le_rfl _ S
  unfold PositiveScope
  rw [evalCube_card, hK.cof_ord]
  by_cases h : (2 : Cardinal.{0}) ^ δ = Order.succ δ
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Theorem 16.1.3: all four formulations of the full-square evaluator
are equivalent, and each entails regularity of the full cube cardinal. -/
theorem evaluator_equivalence_full_square (δ : Cardinal.{0}) (hδ : ℵ₀ ≤ δ) :
    (SmallPresentation δ (EvalCube δ) ↔ FullSectionwise δ) ∧
    (SmallPresentation δ (EvalCube δ) ↔ FullRectangle δ) ∧
    (SmallPresentation δ (EvalCube δ) ↔ JointBorelReader δ) ∧
    (SmallPresentation δ (EvalCube δ) ∨ FullSectionwise δ ∨
      FullRectangle δ ∨ JointBorelReader δ → ((2 : Cardinal.{0}) ^ δ).IsRegular) := by
  have h12 := sectionwise_of_small_presentation hδ
  have h21 := small_presentation_of_sectionwise hδ
  have h31 := small_presentation_of_full_rectangle hδ
  have h43 := full_rectangle_of_joint_borel hδ
  have h2reg (h : FullSectionwise δ) : ((2 : Cardinal.{0}) ^ δ).IsRegular := by
    obtain ⟨e,he⟩ := bare_reader_of_sectionwise hδ h
    exact eval_regular_of_bare_reader hδ he
  have h13 (h : SmallPresentation δ (EvalCube δ)) := full_rectangle_of_small_presentation hδ h
    (h2reg (h12 h))
  have h14 (h : SmallPresentation δ (EvalCube δ)) : JointBorelReader δ := by
    obtain ⟨e,he⟩ := bare_reader_of_sectionwise hδ (h12 h)
    exact joint_borel_of_full_rectangle hδ (h13 h) he
  refine ⟨⟨h12,h21⟩,⟨h13,h31⟩,⟨h14,fun h => h31 (h43 h)⟩,?_⟩
  rintro (h | h | h | h)
  · exact h2reg (h12 h)
  · exact h2reg h
  · exact h2reg (h12 (h31 h))
  · exact h2reg (h12 (h31 (h43 h)))

end InvariantsUniversality.RankPacking

#print axioms InvariantsUniversality.RankPacking.evaluator_equivalence_full_square
