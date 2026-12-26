import IU931OrbitArm

/-! InvariantChoice.tex, lines 2101–2135, Products and orbit relations.
The two clauses have independent carrier, output, and target universes. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set MeasureCategory OrbitCompact HKLColoring

universe u v w u' v' w' z'

theorem printed_products_and_orbit_relations_9_3_1 :
    (∀ {X : ℕ → Type u} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
      {E : ∀ n, Setoid (X n)} [∀ n, Nonempty (X n)], (∀ n, EC.{u,w} (E n)) →
      MeasurableSet (graphOf (productRel E)) ∧ KChoice.{u,v} (productRel E) ∧
      List.TFAE [EC.{u,w} (productRel E), ChoiceM.{u,v} (productRel E),
        ChoiceC.{u,v} (productRel E), ¬ ∃ f, Reduction eThree (productRel E) f,
        {n | ¬ Smooth (E n)}.Finite] ∧
      ((∀ n, DJK.Hyperfinite (E n)) → {n | ¬ Smooth (E n)}.Infinite →
        (∃ f, Reduction eThree (productRel E) f) ∧
        (∃ f, Reduction (productRel E) eThree f))) ∧
    (∀ {G : Type w'} [Group G] [TopologicalSpace G] [PolishSpace G]
      [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
      {X : Type u'} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X],
      Measurable (fun p : G × X => p.1 • p.2) → Classifiable (orbitRel G (X := X)) →
      AdmitsTSI G → MeasurableSet (graphOf (orbitRel G (X := X))) →
      KChoice.{u',v'} (orbitRel G (X := X)) ∧
        List.TFAE [EC.{u',z'} (orbitRel G (X := X)), ChoiceM.{u',v'} (orbitRel G (X := X)),
          ChoiceC.{u',v'} (orbitRel G (X := X)),
          ¬ ∃ f, Reduction eThree (orbitRel G (X := X)) f, GBounded G X]) :=
  ⟨@product_arm.{u,v,w}, @orbit_arm.{u',v',w',z'}⟩

end InvariantsUniversality.ProductsAndOrbit931
