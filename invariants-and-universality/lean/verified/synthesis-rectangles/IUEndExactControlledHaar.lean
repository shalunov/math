import IUEndExactRestrictedMultiplicity

open Set Function Ordinal Order MeasureTheory
open scoped Classical Topology ENNReal
namespace InvariantsUniversality.Chapter18
open InvariantsUniversality.Chapter4.Interval
open InvariantsUniversality.Chapter4.FiberTests
open InvariantsUniversality.Transport.SimultaneousImprovement
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.JointOptimalLaws
noncomputable section
universe u v w z f

abbrev EndExactFairCouplings : Set (Measure (FairTape×FairTape)) :=
  {q | q.fst=fair ℕ ∧ q.snd=fair ℕ}

def endExactFairControlled {X : Type*} (K : Setoid X) (A : X→Set FairTape) : Prop :=
  ∀ y,∃ μ : Measure (FairTape×FairTape),IsFiniteMeasure μ ∧
    ∀ x,K.r x y →
      let R := xorDifference ⁻¹' A x
      let C := {q : EndExactFairCouplings // q.val.restrict R≪μ}
      Nonempty C ∧ (⨆ q : EndExactFairCouplings,q.val R)=(⨆ q : C,q.val.val R)

theorem endExact_fairControlled_of_class_constant {X : Type*} [MeasurableSpace X]
    (K : Setoid X) (A : X→Set FairTape)
    (mA : MeasurableSet {p : X×FairTape | p.2∈A p.1})
    (neA : ∀ x,(A x).Nonempty) (eq : ∀ x y,K.r x y→A x=A y) :
    endExactFairControlled K A := by
  intro y
  obtain ⟨t,ht⟩ := neA y
  let p := endMenuHaarLaw t
  have fin : IsFiniteMeasure p := by
    refine ⟨?_⟩
    rw [← Measure.fst_univ,(endMenuHaarLaw_marginals t).1,measure_univ]
    exact ENNReal.one_lt_top
  refine ⟨p,fin,?_⟩
  intro x h
  let R := xorDifference ⁻¹' A x
  let C := {q : EndExactFairCouplings // q.val.restrict R≪p}
  let c : C := ⟨⟨p,endMenuHaarLaw_marginals t⟩,Measure.restrict_le_self.absolutelyContinuous⟩
  have mAx : MeasurableSet (A x) := (measurable_const.prodMk measurable_id) mA
  have ht' : t∈A x := (eq x y h).symm ▸ ht
  have hx : p R=1 := endExactHaar_success_of_member mAx t ht'
  refine ⟨⟨c⟩,le_antisymm ?_ (iSup_le fun q=>le_iSup (fun q : EndExactFairCouplings=>q.val R) q.val)⟩
  apply (show (⨆ q : EndExactFairCouplings,q.val R)≤1 from iSup_le fun q=>?_).trans
  · rw [← hx]
    exact le_iSup (fun q : C=>q.val.val R) c
  · have prob : q.val Set.univ=1 := by rw [← Measure.fst_univ,q.property.1,measure_univ]
    exact (measure_mono (subset_univ R)).trans_eq prob

/-- The literal Haar restriction of 18.1.1: each reward is only E-invariant,
and its finite controlling law can vary across K-classes. No equality of
events within a K-class is used in the sufficient direction. -/
theorem endExact_Haar_controlled_all_countable_iff
    {a b : Ordinal.{u}} (hc : Countable (Iio a)) (hb₀ : 0<b) (hb : b≤a)
    {X : Type f} [MeasurableSpace X] [StandardBorelSpace X]
    {J : Type v} [Countable J] {I : Type w} {Y : I→Type z}
    [∀ i,MeasurableSpace (Y i)] [∀ i,Nonempty (Y i)]
    (S T : I→Set J) (Q : ∀ i,Chapter1.Relation (Y i)) (hQ : ∀ i y,Q i y y)
    (F : Setoid X)
    (hE : Chapter1.Reduces (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel F.r ∧
      Chapter1.Reduces F.r (FS (instantiatedPrintedIntervalTheorem a hc).L a).rel) :
    let hcB := countableOrdinalDown hc hb
    let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
    (∀ j, CutAdmissible (a:=a) (instantiatedPrintedIntervalTheorem a hc).L S T Q j →
        Chapter1.cut j Set.univ+b≤a) ↔
    ∀ (K : J→Setoid X), (∀ j,AnalyticBorelGraph (K j).r) →
      (∀ j x y,F.r x y→(K j).r x y) → Chapter1.satisfiesKernelRules S T Q (fun j=>(K j).r) →
      ∀ (N : Type v) [Countable N] (obs : N→J) (A : N→X→Set FairTape),
        (∀ j,MeasurableSet {p : X×FairTape | p.2∈A j p.1}) →
        (∀ j x,(A j x).Nonempty) → (∀ j x y,F.r x y→A j x=A j y) →
        (∀ j,endExactFairControlled (K (obs j)) (A j)) →
        ∃ (r : Diagram D→X) (q : N→Measure (FairTape×FairTape)),Measurable r ∧
          (∀ x y,Prefix D b x y ↔ F.r (r x) (r y)) ∧
          (∀ j,(q j).fst=fair ℕ ∧ (q j).snd=fair ℕ) ∧
          ∀ j z,0<q j (xorDifference ⁻¹' A j (r z)) := by
  let hcB := countableOrdinalDown hc hb
  let D := printedDiagramSpec (instantiatedPrintedIntervalTheorem b hcB).schedule
  constructor
  · intro hcut K hKa hK hRule N _ obs A mA neA iA ctr
    let S₀ (j : N) : Set (X×FairTape) := {p | p.2∈A j p.1}
    have hf (j : N) : ∀ ⦃x y⦄,F.r x y → JointSection (S₀ j) x=JointSection (S₀ j) y := by
      intro x y h
      change A j x=A j y
      exact iA j x y h
    let tasks (j : N) := fairDifferenceExperiment F (S₀ j) (mA j) (hf j)
    have unit (j : N) (x : X) :
        (⨆ q : (tasks j).Q,q.val (JointSection (tasks j).S x))=1 := by
      obtain ⟨t,ht⟩ := neA j x
      have mem : endMenuHaarLaw t∈(tasks j).Q := endMenuHaarLaw_marginals t
      apply le_antisymm (iSup_le fun q=> (measure_mono (subset_univ _)).trans_eq ((tasks j).prob _ q.property))
      have hOne : endMenuHaarLaw t (JointSection (tasks j).S x)=1 :=
        endExactHaar_success_of_member ((measurable_const.prodMk measurable_id) (mA j)) t ht
      rw [← hOne]
      exact le_iSup (fun q : (tasks j).Q=>q.val (JointSection (tasks j).S x)) ⟨_,mem⟩
    obtain ⟨g,p,mg,hg,mP,hP⟩ := printed_endMenu_unit_value hc hb₀ hb S T Q hQ F
      hE.1 hcut K hKa hK hRule obs tasks ctr unit
    refine ⟨g,p,mg,hg,mP,fun j x=>?_⟩
    have h := hP j x
    change p j (xorDifference ⁻¹' A j (g x))=1 at h
    rw [h]
    exact zero_lt_one
  · intro H
    apply (endExact_Haar_all_countable_iff hc hb₀ hb S T Q hQ F hE).mpr
    intro K hKa hK hRule N _ obs A mA neA eq
    exact H K hKa hK hRule N obs A mA neA
      (fun j x y h=>eq j x y (hK (obs j) x y h))
      (fun j=>endExact_fairControlled_of_class_constant (K (obs j)) (A j) (mA j) (neA j) (eq j))

#print axioms endExact_fairControlled_of_class_constant
#print axioms endExact_Haar_controlled_all_countable_iff

end
end InvariantsUniversality.Chapter18
