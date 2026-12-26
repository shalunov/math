import IU931Products
import IU931Realization
import IU931SigmaObstruction

/-! §9.3.1. The implications below hold for arbitrary Polish groups. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open MeasureTheory MeasureCategory OrbitCompact

universe u v w z

variable {G : Type w} [Group G] [TopologicalSpace G] [PolishSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

theorem orbit_consequences (act : Measurable (fun p : G × X => p.1 • p.2))
    (classif : Classifiable (orbitRel G (X := X))) :
    KChoice.{u,v} (orbitRel G (X := X)) ∧
    (EC.{u,z} (orbitRel G (X := X)) →
      ChoiceM.{u,v} (orbitRel G (X := X)) ∧
      ChoiceC.{u,v} (orbitRel G (X := X)) ∧ GBounded G X) ∧
    (ChoiceM.{u,v} (orbitRel G (X := X)) → ¬ ∃ f, Reduction eThree (orbitRel G (X := X)) f) ∧
    (ChoiceC.{u,v} (orbitRel G (X := X)) → ¬ ∃ f, Reduction eThree (orbitRel G (X := X)) f) ∧
    (GBounded G X → ¬ ∃ f, Reduction eThree (orbitRel G (X := X)) f) :=
  ⟨classifiable_k classif, fun ec => ⟨ec_measure ec, ec_category ec, ec_bounded act ec⟩,
    measure_no_eThree, category_no_eThree, bounded_no_eThree⟩

end InvariantsUniversality.ProductsAndOrbit931
