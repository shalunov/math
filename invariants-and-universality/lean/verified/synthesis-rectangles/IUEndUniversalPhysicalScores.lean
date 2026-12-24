import IUEndUniversalCommonCut

open Set Function Ordinal Order MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section
universe u v w z f g

/-- Physical fixed scores on a genuine Borel reduction of the test
relation, with arbitrary nonempty standard Borel source. -/
def EndUniversalFixedScores
    {X : Type f} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z]
    {J : Type v} (F : Chapter1.Relation Z) (E : Chapter1.Relation X)
    (U : Set J) (R : J→X→Set (FairTape×FairTape)) (good : ℝ≥0∞→Prop) : Prop :=
  ∃ r : Z→X,Measurable r ∧ (∀ x y,F x y ↔ E (r x) (r y)) ∧
    ∀ i∈U,∃ q∈EndExactFairCouplings,∀ z,good (q (R i (r z)))

theorem endUniversal_unit_of_joint_class
    {X : Type f} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z]
    {J : Type v} (F : Chapter1.Relation Z) (E : Chapter1.Relation X)
    (U : Set J) (K : J→Setoid X) (R : J→X→Set (FairTape×FairTape))
    (same : ∀ i x y,(K i).r x y→R i x=R i y)
    (one : ∀ i x,∃ q∈EndExactFairCouplings,q (R i x)=1)
    (h : ∃ x,Chapter1.Reduces F
      (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint (fun i=>(K i).r) U) x))) :
    EndUniversalFixedScores F E U R (fun t=>t=1) := by
  obtain ⟨x,f,mf,rf⟩ := h
  refine ⟨fun z=>(f z).val,measurable_subtype_coe.comp mf,rf,fun i hi=>?_⟩
  obtain ⟨q,hq,eq⟩ := one i x
  refine ⟨q,hq,fun z=>?_⟩
  rw [same i _ _ ((K i).symm ((f z).property i hi)),eq]

theorem endUniversal_unit_implies_half
    {X : Type f} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z]
    {J : Type v} (F : Chapter1.Relation Z) (E : Chapter1.Relation X)
    (U : Set J) (R : J→X→Set (FairTape×FairTape))
    (h : EndUniversalFixedScores F E U R (fun t=>t=1)) :
    EndUniversalFixedScores F E U R (fun t=>1/2<t) := by
  obtain ⟨r,mr,rr,h⟩ := h
  refine ⟨r,mr,rr,fun i hi=>?_⟩
  obtain ⟨q,hq,h₁⟩ := h i hi
  refine ⟨q,hq,fun z=>?_⟩
  rw [h₁ z]
  norm_num

/-- Strict half is forced by disjointness of two distinct class events,
not by optimization or the stronger positive-score jump theorem. -/
theorem endUniversal_joint_class_of_half
    {X : Type f} [MeasurableSpace X] {Z : Type g} [MeasurableSpace Z] [Nonempty Z]
    {J : Type v} (F : Chapter1.Relation Z) (E : Chapter1.Relation X)
    (U : Set J) (K : J→Setoid X) (R : J→X→Set (FairTape×FairTape))
    (meas : ∀ i x,MeasurableSet (R i x))
    (disj : ∀ i x y,¬(K i).r x y → Disjoint (R i x) (R i y))
    (h : EndUniversalFixedScores F E U R (fun t=>1/2<t)) :
    ∃ x,Chapter1.Reduces F
      (Chapter1.restrictRel E (Chapter1.pointClass (Chapter1.joint (fun i=>(K i).r) U) x)) := by
  classical
  obtain ⟨r,mr,rr,h⟩ := h
  let z₀ : Z := Classical.choice ‹Nonempty Z›
  let x := r z₀
  have same (z : Z) (i : J) (hi : i∈U) : (K i).r x (r z) := by
    by_contra neq
    obtain ⟨q,hq,hgt⟩ := h i hi
    have qu : q Set.univ=1 := by rw [← Measure.fst_univ,hq.1,measure_univ]
    have v : q (R i x)+q (R i (r z))≤1 := by
      rw [← measure_union (disj i _ _ neq) (meas i _),← qu]
      exact measure_mono (subset_univ _)
    have e₀ : 1/2 < q (R i x) := hgt z₀
    have e₁ := hgt z
    have sum : (1/2:ℝ≥0∞)+(1/2:ℝ≥0∞)<q (R i x)+q (R i (r z)) := by
      exact ENNReal.add_lt_add e₀ e₁
    rw [ENNReal.add_halves] at sum
    exact sum.not_ge v
  exact ⟨x,fun z=>⟨r z,same z⟩,mr.subtype_mk,rr⟩

#print axioms endUniversal_unit_of_joint_class
#print axioms endUniversal_joint_class_of_half

end
end InvariantsUniversality.Chapter18
