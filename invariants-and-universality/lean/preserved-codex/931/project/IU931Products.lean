import IU931Choice
import IU931Tagged
import IU911

/-! Products and orbit relations, §9.3.1, first arm. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureTheory MeasureCategory OrbitCompact HKLColoring

universe u v w

theorem classifiable_k {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (h : Classifiable E) : KChoice.{u,v} E :=
  choice_of_all_decompositions ((printed_9_1_1.{u,v,0} E).1 h)

variable {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    {E : ∀ n, Setoid (X n)}

theorem product_classifiable (h : ∀ n, EC.{u,w} (E n)) : Classifiable (productRel E) := by
  obtain ⟨c,mc,red⟩ := tagged_classifier h
  exact ranges_to_structures _ c mc red

/-- All equivalences in the product arm, with the hyperfinite consequence
on the same carrier and the same coordinatewise equivalence. -/
theorem product_arm [∀ n, Nonempty (X n)] (h : ∀ n, EC.{u,w} (E n)) :
    MeasurableSet (graphOf (productRel E)) ∧ KChoice.{u,v} (productRel E) ∧
    List.TFAE [EC.{u,w} (productRel E), ChoiceM.{u,v} (productRel E),
      ChoiceC.{u,v} (productRel E), ¬ ∃ f, Reduction eThree (productRel E) f,
      {n | ¬ Smooth (E n)}.Finite] ∧
    ((∀ n, DJK.Hyperfinite (E n)) → {n | ¬ Smooth (E n)}.Infinite →
      (∃ f, Reduction eThree (productRel E) f) ∧
      (∃ f, Reduction (productRel E) eThree f)) := by
  have m (n : ℕ) : MeasurableSet (graphOf (E n)) := by
    obtain ⟨_,_,_,_,_,d,_⟩ := h n
    exact d.source
  refine ⟨product_borel m,classifiable_k (product_classifiable h),?_,
    fun hf hi => ⟨infinite_reduction m hi,hyperfinite_reduction hf⟩⟩
  tfae_have 1 → 2 := ec_measure
  tfae_have 1 → 3 := ec_category
  tfae_have 2 → 4 := measure_no_eThree
  tfae_have 3 → 4 := category_no_eThree
  tfae_have 4 → 5 := fun hn => by
    by_contra hi
    exact hn (infinite_reduction m hi)
  tfae_have 5 → 1 := finite_ec h
  tfae_finish

end InvariantsUniversality.ProductsAndOrbit931
