import IU4102SpacedSchedule
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Construct the actual full raw addressed diagram space and its quotient
inside a single model. Neither the spacing, the word/parent layout, the
raw carrier, the rankwise evaluator nor the quotient are supplied inputs.
The only countability input is the internal injection a ↪ ω. The remaining
comparison Y ≅ Q_a, the interval theorem and the canonizer are separate. -/
theorem actualAddressUniverse (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (countable : emb (el a) (el w)) :
    ∃ L C E Q W P X A G K M B F' R Y q,
      ladder w a L ∧ SpacedLadders w a L ∧
      (∃ z, z ∈ w ∧ void z ∧ ∀ t n y, rel L t n y → TripleRank w a z y) ∧
      tower w a L C E Q ∧ PhysicalWordBijections w a L W ∧ RawAddressLayout w a L W P ∧
      (∀ D, D ∈ X ↔ RawAddressData w a D) ∧ fam B (el X) ∧
      (∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J) ∧
      RankLabels X a F' ∧ fam R (el a) ∧ LabelQuotient X Y a F' q ∧
      (∀ z, z ∈ Y ↔ cls (el X) (meet R a) z) ∧
      (∀ j D U, le j a → D ∈ X → U ∈ X →
        (meet R j D U ↔ ∀ i, i ∈ j → EvaluatedMatch B E i D U)) ∧
      ∀ D Z, val q D Z → ∀ U, U ∈ Z ↔ U ∈ X ∧ ∀ i, i ∈ a → EvaluatedMatch B E i D U := by
  obtain ⟨L,l,sp,triples⟩ := actualSpacedLadders H hw ha countable
  obtain ⟨C,E,Q,tw⟩ := towerExists H hw ha l
  obtain ⟨W,hW⟩ := actualPhysicalWordBank H hw ad ha l sp
  obtain ⟨P,lay,_⟩ := actualLayoutFromSpacedWords H hw ha l sp hW
  obtain ⟨X,A,G,K,M,B,F',R,Y,q,hX,hB,eB,hF,_,hR,hq,er,ey,eq⟩ :=
    actualEvaluatedRawQuotient H hw ha l tw lay
  refine ⟨L,C,E,Q,W,P,X,A,G,K,M,B,F',R,Y,q,l,sp,triples,tw,hW,lay,hX,hB,eB,hF,hR,hq,ey,?_,eq⟩
  intro j D U ja dX uX
  exact ⟨fun h i ij => ((er i D U (subOfLe ha ja i ij)).mp (h i ij)).2.2,
    fun h i ij => (er i D U (subOfLe ha ja i ij)).mpr ⟨dX,uX,h i ij⟩⟩

end IU4102.Native
