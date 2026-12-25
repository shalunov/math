import IUGregoryActualOriginalClassifierPinnedHull
import IUGregoryActualFirstJumpNormalization
import IUGregoryActualFixedBorelHullAntichainConsumer
import IUGregoryActualC1GammaCertificateProjection

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryCollapse InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.GregoryFragment.ClosedCodeWitness
open scoped Classical
universe fixedClassifierX

/-- A specific exact code pair for the original observed classifier.
The input g is any Borel raw first-jump reduction: it may repeat rows,
and its range may be finite. The extra rows have one fixed disjoint tag. -/
structure FixedOriginalClassifierBank {X : Type fixedClassifierX} [MeasurableSpace X]
    (C : HostBorelCoding X) (g : X→ValueList) where
  cH : EnumerationTest
  L : BorelReadBank
  hostExact : ∀ q,cH.eval q↔q∈C.code '' (univ : Set X)
  rowsExact : ∀ q,L.read q=normalizedOriginal (g (C.back q))

theorem fixedOriginalClassifierBank_exists {X : Type fixedClassifierX} [MeasurableSpace X]
    (C : HostBorelCoding X) (g : X→ValueList) (mg : Measurable g) :
    Nonempty (FixedOriginalClassifierBank C g) := by
  obtain ⟨cH,L,hH,hL⟩ := originalClassifier_exact_read_banks C (univ : Set X)
    MeasurableSet.univ (normalizedOriginal ∘ g) (normalizedOriginal_measurable.comp mg)
  exact ⟨⟨cH,L,hH,hL⟩⟩

/-- The acceptable certificate set only certifies this one closed
classifier bank; no assumption about classifiers with unrelated codes. -/
def FixedComparisonGammaCertificate (cH : EnumerationTest) (L : BorelReadBank) : Prop :=
  ∃ (e : ℕ→ForbiddenCylinder),Surjective e ∧
  ∃ accept : Set (ActualAnalyticGammaCode×Baire),MeasurableSet accept ∧
    let F := originalClosedBank cH L
    (∀ a w : Baire,(actualAnalyticGammaCode e (originalComparisonBank F a),w)∈accept →
      ∃ (D : Type) (R : RelationTape D),
        ¬ Countable D ∧ RawSatisfies R (analyticCommitmentSentence (originalComparisonBank F a))) ∧
    (∀ a : Baire,∀ (D : Type) (R : RelationTape D),
      ¬ Countable D → RawSatisfies R (analyticCommitmentSentence (originalComparisonBank F a)) →
      ∃ w : Baire,(actualAnalyticGammaCode e (originalComparisonBank F a),w)∈accept)

/-- Consume the actual originally marked fragment only after b
has been produced and its original bit-language models are known
countable. The Γ producer is an explicit interface, not manufactured here. -/
def FixedHullProperGamma : Prop :=
  ∀ b : EnumerationTest,
    (∀ (D : Type) (R : RelationTape D),RawSatisfies R (borelHullSentence b)→Countable D) →
    ∃ P : Fragment,∀ S T : Set Cantor,
      RawSatisfies (bitTape (Subtype.val : S→Cantor)) (borelHullSentence b) →
      RawSatisfies (bitTape (Subtype.val : T→Cantor)) (borelHullSentence b) →
      ElementaryOn P S T → S≠T →
      ∃ (D : Type) (R : RelationTape D),
        ¬ Countable D ∧ RawSatisfies R (borelHullSentence b)

/-- Printed (2)→(3) consumer, restricted to the actually chosen
code pair and independent product. No injectivity assumption on the
input enumeration. The resulting record ranges recover precisely
the original J₁ equivalence classes. -/
theorem actual_fixed_classifier_antichain_of_Gamma
    {X : Type fixedClassifierX} [MeasurableSpace X] [StandardBorelSpace X]
    (C : HostBorelCoding X) (F : Setoid X) (g : X→ValueList) (mg : Measurable g)
    (red : ∀ x y,F.r x y↔range (g x)=range (g y))
    (bank : FixedOriginalClassifierBank C g)
    (pin : ∀ (S : Set Cantor) [Infinite S],
      HostBooleanPinnedOn C
        (actualPosetROIndependentProduct (CollapseCondition S) (CollapseCondition S)) F.r univ)
    (firstΓ : FixedComparisonGammaCertificate bank.cH bank.L)
    (secondΓ : FixedHullProperGamma) :
    ∃ f : X→ValueList,Measurable f ∧ AnalyticSet (range f) ∧
      (∀ x y,F.r x y↔range (f x)=range (f y)) ∧
      ∀ x y,range (f x)⊆range (f y)→F.r x y := by
  let g0 := normalizedOriginal ∘ g
  have mg0 : Measurable g0 := normalizedOriginal_measurable.comp mg
  have r0 (x y : X) : F.r x y↔range (g0 x)=range (g0 y) :=
    (red x y).trans (normalizedOriginal_ranges_eq_iff (g x) (g y)).symm
  have hj : ∀ x,bank.cH.eval x → Injective (bank.L.read x) := by
    intro x _
    rw [bank.rowsExact x]
    exact normalizedOriginal_injective_rows _
  have hp (S : Set Cantor) [Infinite S] :
      BooleanCodeRangePinnedOn
        (actualPosetROIndependentProduct (CollapseCondition S) (CollapseCondition S))
        bank.L {q | bank.cH.eval q} :=
    originalHostPin_transports_to_classifier_codes C _ F.r univ g0 r0 bank.cH bank.L
      bank.hostExact bank.rowsExact (pin S)
  obtain ⟨e,onto,accept,ma,sound,complete⟩ := firstΓ
  let B := originalClosedBank bank.cH bank.L
  have hA : AnalyticSet (actualUncountableCommitmentModelSet (originalComparisonBank B)) :=
    actualUncountableCommitmentModelSet_analytic_of_actual_Gamma_validator e
      (originalComparisonBank B) (fun b=>(originalComparisonBank_mem_open B b).measurableSet)
      accept ma sound complete
  obtain ⟨b,old,small⟩ :=
    original_classifier_has_printed_borel_hull_sentence bank.L bank.cH e onto hj hp hA
  have old0 (x : X) :
      RawSatisfies (bitTape (Subtype.val : range (g0 x)→Cantor)) (borelHullSentence b) := by
    have hx : bank.cH.eval (C.code x) := (bank.hostExact _).mpr ⟨x,mem_univ x,rfl⟩
    have h := old (C.code x) hx
    rw [bank.rowsExact (C.code x),C.back_code] at h
    exact h
  obtain ⟨P,proper⟩ := secondΓ b small
  exact printed_borel_hull_and_gamma_produce_original_antichain
    F.r g0 mg0 r0 b P old0 small proper

/-- Empty target domains need no host inverse. In the nonempty case the
fixed actual classifier bank and its proof are consumed unchanged. -/
theorem actual_rawFirstJump_pin_to_antichain_of_fixed_Gamma
    {X : Type fixedClassifierX} [MeasurableSpace X] [StandardBorelSpace X]
    (F : Setoid X) (g : X→ValueList) (mg : Measurable g)
    (red : ∀ x y,F.r x y↔range (g x)=range (g y))
    (pin : ∀ (C : HostBorelCoding X) (S : Set Cantor) [Infinite S],
      HostBooleanPinnedOn C
        (actualPosetROIndependentProduct (CollapseCondition S) (CollapseCondition S)) F.r univ)
    (firstΓ : Nonempty X → ∃ C : HostBorelCoding X,
      ∃ bank : FixedOriginalClassifierBank C g,FixedComparisonGammaCertificate bank.cH bank.L)
    (secondΓ : FixedHullProperGamma) :
    ∃ f : X→ValueList,Measurable f ∧ AnalyticSet (range f) ∧
      (∀ x y,F.r x y↔range (f x)=range (f y)) ∧
      ∀ x y,range (f x)⊆range (f y)→F.r x y := by
  by_cases h : Nonempty X
  · obtain ⟨C,bank,hb⟩ := firstΓ h
    exact actual_fixed_classifier_antichain_of_Gamma C F g mg red bank (pin C) hb secondΓ
  · have empty_range : range g = ∅ := by
      ext q
      exact ⟨fun ⟨x,_⟩ => (h ⟨x⟩).elim,fun no => no.elim⟩
    exact ⟨g,mg,empty_range.symm ▸ analyticSet_empty,red,fun x => (h ⟨x⟩).elim⟩

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.fixedOriginalClassifierBank_exists
#print axioms InvariantsUniversality.GregoryFragment.actual_fixed_classifier_antichain_of_Gamma
#print axioms InvariantsUniversality.GregoryFragment.actual_rawFirstJump_pin_to_antichain_of_fixed_Gamma
