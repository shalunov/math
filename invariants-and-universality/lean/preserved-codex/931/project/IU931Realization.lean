import IU931Bounded
import IU931VaughtBasis
import IU931VaughtCore
import IU931VaughtRegular
import IUGdeltaPolishSubtypeStock
import PrintedLocallyFiniteModels

/-! Simultaneous realization of Vaught transforms for a Borel action,
and the implication from essential countability to G-boundedness. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set TopologicalSpace MeasureTheory

universe u v w

variable {G : Type w} [Group G] [TopologicalSpace G] [PolishSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

/-- For each requested family, the group times the Gδ core of the
auxiliary Polish topology maps openly and continuously onto the same
carrier with the Vaught topology. -/
theorem vaught_realization (act : Measurable (fun p : G × X => p.1 • p.2)) :
    VaughtRealization G X := by
  intro D hc hd
  obtain ⟨t, B, pol, eq, cb, b, sub, cl, vc⟩ := exists_vaught_basis act hc hd
  let : TopologicalSpace X := t
  let : BorelSpace X := ⟨eq.symm⟩
  obtain ⟨sc, met⟩ := vaught_metrizable cb b vc act
  have ca := continuousSMul_vTopology G B
  obtain ⟨gδ, co, op, su⟩ := vCore_map cb b cl vc act ca
  let : PolishSpace (vCore G B) := gdelta_polish_subtype gδ
  have hp : @PolishSpace X (vTopology G B) :=
    @Transport.RadialModels.OpenImage.polish_of_open_surjection
      (G × vCore G B) X _ _ (vTopology G B) met sc _ co op su
  have sep : @T2Space X (vTopology G B) := by
    let : TopologicalSpace X := vTopology G B
    infer_instance
  refine ⟨vTopology G B, hp, vTopology_borel vc sep, ca, ?_⟩
  intro A hA W hW
  exact isOpen_generateFrom_of_mem ⟨A, sub hA, W, hW, rfl⟩

/-- The reduction to a countable Borel relation supplies the tests
used by the local orbit closure argument. -/
theorem ec_bounded (act : Measurable (fun p : G × X => p.1 • p.2))
    (h : EC.{u,v} (orbitRel G (X := X))) : GBounded G X :=
  ec_gbounded (vaught_realization act) h

end InvariantsUniversality.ProductsAndOrbit931
