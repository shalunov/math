import IU931ClassifiableIC
import IU931OrbitConsequences

/-! The reverse implication and the full orbit clause of §9.3.1.
The earlier forward implications work even without the two printed
hypotheses on the group metric and Borelness of the orbit graph. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open MeasureCategory OrbitCompact HKLColoring

universe u v w z
variable {G : Type w} [Group G] [t : TopologicalSpace G] [PolishSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

theorem orbit_no_E3_implies_EC (act : Measurable (fun p : G × X => p.1 • p.2))
    (classif : Classifiable (orbitRel G (X := X)))
    (tsi : AdmitsTSI G) (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    (no : ¬ ∃ f, Reduction eThree (orbitRel G (X := X)) f) :
    EC.{u,z} (orbitRel G (X := X)) := by
  obtain ⟨m,τ,eq,cm,li,ri,pol,bx,cont⟩ := action_model tsi act
  subst t
  by_contra ne
  exact not_ic_of_no_eThree_non_ec li ri act bor no ne (classifiable_ic li ri bor classif)

theorem orbit_arm (act : Measurable (fun p : G × X => p.1 • p.2))
    (classif : Classifiable (orbitRel G (X := X)))
    (tsi : AdmitsTSI G) (bor : MeasurableSet (graphOf (orbitRel G (X := X)))) :
    KChoice.{u,v} (orbitRel G (X := X)) ∧
      List.TFAE [EC.{u,z} (orbitRel G (X := X)), ChoiceM.{u,v} (orbitRel G (X := X)),
        ChoiceC.{u,v} (orbitRel G (X := X)),
        ¬ ∃ f, Reduction eThree (orbitRel G (X := X)) f, GBounded G X] := by
  obtain ⟨k,ec,m,c,b⟩ := orbit_consequences.{u,v,w,z} act classif
  refine ⟨k,?_⟩
  tfae_have 1 → 2 := fun h => (ec h).1
  tfae_have 1 → 3 := fun h => (ec h).2.1
  tfae_have 1 → 5 := fun h => (ec h).2.2
  tfae_have 2 → 4 := m
  tfae_have 3 → 4 := c
  tfae_have 5 → 4 := b
  tfae_have 4 → 1 := orbit_no_E3_implies_EC act classif tsi bor
  tfae_finish

end InvariantsUniversality.ProductsAndOrbit931
