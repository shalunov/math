import IUEndExactControlledHaar

open Set Function Ordinal Order MeasureTheory Topology
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section
universe u v w z f

/-- One canonization of the given analytic bank determines all lower
fiber degrees at once; only the class witnesses may depend on U.
This retains the actual single vector rather than optimizing it
away in the pointwise conditional lower theorem. -/
theorem endUniversal_one_vec_all_lower_fibers
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0<a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)]
    (E : Chapter1.Relation X) (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i))
    (hfwd : Chapter1.Reduces (FS M.L a).rel E)
    (K : J→Chapter1.Relation X)
    (hKa : let := upgradeStandardBorel X; Chapter1.AnalyticCoarsenings E K)
    (hRule : Chapter1.satisfiesKernelRules S T Q K) :
    ∃ j,CutAdmissible (a:=a) M.L S T Q j ∧
      ∀ U,∃ x,Chapter1.Reduces (IntervalCode M.L (Chapter1.tail a (Chapter1.cut j U))).rel
        (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint K U) x)) := by
  let := upgradeStandardBorel X
  let _ : Countable (Rank a) := hc
  let D := printedDiagramSpec M.schedule
  let _ : PolishSpace (ActualDiagram M) := diagramPolish D
  let _ : BorelSpace (ActualDiagram M) := actualDiagramBorel hc M
  let P := ActualPrefix M
  obtain ⟨r,hr,he⟩ := (actual_prefix_to_fs ha M).trans hfwd
  let L := M.L
  have hPulled := Chapter1.pull_analytic_coarsenings hKa hr he
  obtain ⟨g,j,mg,hj,hg,heK⟩ := actual_analytic_canonization_of_411 hc ha M _ hPulled
  let f : ActualDiagram M → X := r ∘ g
  have mf : Measurable f := hr.comp mg
  have fE : ∀ x y,P a x y ↔ E (f x) (f y) := fun x y => (hg x y).trans (he (g x) (g y))
  have fK : ∀ i x y,K i (f x) (f y) ↔ P (j i) x y := heK
  let B := fun k => IntervalCode L k
  have hA : CutAdmissible (a:=a) L S T Q j := by
    refine ⟨hj,fun r₀ => ?_⟩
    exact (Chapter1.restrictionToAClass (actualPrefixChain M) hj mf fE fK
      (S r₀) (T r₀) (B (Chapter1.tail (Chapter1.cut j (T r₀)) (Chapter1.cut j (S r₀)))).rel
      (B (Chapter1.tail a (Chapter1.cut j (S r₀)))).rel (Q r₀)
      (actualClassMaximum hc M _ _ (Chapter1.cut_le_height hj (T r₀)))
      (actualClassMaximum hc M _ _ le_rfl)).2.1 (hRule r₀)
  refine ⟨j,hA,fun U=>?_⟩
  exact (Chapter1.restrictionToAClass (actualPrefixChain M) hj mf fE fK U U
    (B (Chapter1.tail (Chapter1.cut j U) (Chapter1.cut j U))).rel
    (B (Chapter1.tail a (Chapter1.cut j U))).rel E
    (actualClassMaximum hc M _ _ (Chapter1.cut_le_height hj U))
    (actualClassMaximum hc M _ _ le_rfl)).2.2.1

#print axioms endUniversal_one_vec_all_lower_fibers
end
end InvariantsUniversality.Chapter18
