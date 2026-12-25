module
public import PrintedComparisonCumulativeSufficiency

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory Cardinal

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
universe u
variable {S : Type u} {B I : Type*} [MeasurableSpace S] [MeasurableSpace B] [Nonempty I]

theorem actualOriginalBank_markedPrincipalChart {p : S → B} (hp : Measurable p)
    (m : Measure B) [IsFiniteMeasure m] (G : I → Measure S)
    (hG : ∀ i,(G i).map p = m) :
    ∃ P : OriginalFibreBank p hp m, ∃ D : OriginalFibreDeck P,
      (∀ w : Measure S, IsFiniteMeasure w →
        (CountablyGeneratedAC G w ↔ CountablyGeneratedAC P.row w)) ∧
      Nonempty (MarkedPositiveCoordinates G
        (fun j : P.slots => (m.restrict (P.domain j)).prod (D.laws (P.type j))) p (fun _ => Prod.fst)) := by
  obtain ⟨P,hP⟩ := actual_original_fibre_bank p hp m G hG
  obtain ⟨D⟩ := original_bank_has_fibre_deck P
  exact ⟨P,D,hP,whole_original_deck_coordinates P D hP⟩

theorem actualPrintedTailFields_exist (G : I → Measure S) [∀ i,IsFiniteMeasure (G i)]
    {p : S → B} (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hG : ∀ i,(G i).map p = m) :
    ∃ c : Cardinal.{u} → B → Cardinal.{u}, PrintedTailFields p G m c := by
  obtain ⟨_,c,_,hc,_⟩ := printed_11_4_1_local_multiplicities p hp m G hG
  exact ⟨c,hc⟩

#print axioms actualOriginalBank_markedPrincipalChart
#print axioms actualPrintedTailFields_exist
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
