import Steifer.GoodSet
import Steifer.Calibration
import Steifer.Chart
import RangeStatement

/-! Close the actual §9.4.16 range-cofinality input. Every Borel
countable-to-one native Turing self-homomorphism is used on the
original physical tape b interleaved with the injective encoding of
a logical column tape. This gives an actual range point above b;
no claim that the redundant raw rational names have fair measure. -/

open Set Function MeasureTheory Part
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.SmoothFiber9416.SharpUpper
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped ENNReal

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

noncomputable def actualSteiferInput (b : Tape) (z : LogicalColumnTape) : Tape :=
  physicalInterleaveTape b (readChart z)

theorem actualSteiferInput_measurable (b : Tape) : Measurable (actualSteiferInput b) := by
  apply measurable_pi_iff.mpr
  intro k
  by_cases h : k%2=0
  · simpa only [actualSteiferInput,physicalInterleaveTape,ite_eq_left h] using
      (measurable_const : Measurable (fun _ : LogicalColumnTape => b (k/2)))
  · simpa only [actualSteiferInput,physicalInterleaveTape,ite_eq_right h,Function.comp_def] using
      ((measurable_pi_apply (k/2)).comp readChart_measurable)

theorem actualSteiferInput_injective (b : Tape) : Injective (actualSteiferInput b) := by
  intro x y h
  apply readChart_injective
  funext k
  have he := congrFun h (2*k+1)
  have hM : (2*k+1)%2≠0 := by omega
  have hD : (2*k+1)/2=k := by omega
  simpa only [actualSteiferInput,physicalInterleaveTape,ite_eq_right hM,hD] using he

theorem actualSteiferInput_child_sameDegree (b : Tape) (z : LogicalColumnTape) (i : Fin 64) :
    actualTapeDegreeSame (actualSteiferInput b z) (actualSteiferInput b (logicalShuffledChild i z)) := by
  have h := physicalLogicalShuffle_sameDegree i z
  refine ⟨physicalInterleaveTape_least (physicalInterleaveTape_left_reduces _ _)
    (physicalTapeReducesTo_trans h.1 (physicalInterleaveTape_right_reduces _ _)),
    physicalInterleaveTape_least (physicalInterleaveTape_left_reduces _ _)
    (physicalTapeReducesTo_trans h.2 (physicalInterleaveTape_right_reduces _ _))⟩

theorem actualSteiferNativeRangeCofinality_from_actualDecoder :
    InvariantsUniversality.SmoothFiber9416.actualSteiferRangeCofinality := by
  intro f mf hCount hHom b
  let F := f ∘ actualSteiferInput b
  have mF : Measurable F := mf.comp (actualSteiferInput_measurable b)
  have hF (y : Tape) : {z | F z=y}.Countable :=
    (hCount y).preimage (actualSteiferInput_injective b)
  have hChild (z : LogicalColumnTape) (i : Fin 64) :
      physicalTapeReducesTo (F (logicalShuffledChild i z)) (F z) :=
    (hHom _ _ (actualSteiferInput_child_sameDegree b z i)).2
  let lead (z : LogicalColumnTape) := z (0,0)
  have mLead : Measurable lead := measurable_pi_apply _
  have mChild (i : Fin 64) : Measurable (logicalShuffledChild i) :=
    logicalHaarCoordinateReindex_measurable (steiferColumnAddressShuffle i)
  obtain ⟨l,_,Q,U,mU,hU,hQ⟩ := actualSteiferTaggedChildOracleSmallExceptionalLocus
    actualLogicalHaar F lead logicalShuffledChild mF mLead mChild hF hChild
    (ε := (1/64 : ℝ)) (by norm_num)
  let D (z : LogicalColumnTape) := actualZeroDelimiterTag (lead z) (l z) (F z)
  have hL (z : LogicalColumnTape) : D z 0=z (0,0) := actualZeroDelimiterTag_lead _ _ _
  obtain ⟨E,_,hE,hGet⟩ := actualSteiferLogicalChart_large_goodSet Q D b U mU hU hL hQ
  have hNon : ∃ z : LogicalColumnTape, z∉E := by
    by_contra h
    have hAll : E=Set.univ := Set.eq_univ_of_forall (fun z => Classical.not_not.mp (fun hz => h ⟨z,hz⟩))
    rw [hAll,measure_univ] at hE
    have hSmall : (1 : ℝ) ≤ 1/16 := by
      simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using
        (ENNReal.toReal_le_toReal ENNReal.one_ne_top
          (ENNReal.div_ne_top ENNReal.one_ne_top (by simp))).mpr hE
    exact (by norm_num : ¬ (1 : ℝ) ≤ 1/16) hSmall
  obtain ⟨z,hz⟩ := hNon
  let z' := actualSteiferLogicalFlip b 0 z
  have hG : physicalTapeReducesTo b (physicalInterleaveTape (D z) (D z')) := hGet z hz
  have hDirect (w : LogicalColumnTape) : physicalTapeReducesTo (D w) (F w) :=
    actualZeroDelimiterTag_native (lead w) (l w) (F w)
  have hSame : actualTapeDegreeSame (F z) (F z') :=
    hHom _ _ (physicalLogicalDisplacedFlip_sameDegree b 0 z)
  have hTo : physicalTapeReducesTo (D z') (F z) :=
    physicalTapeReducesTo_trans (hDirect z') hSame.2
  exact ⟨actualSteiferInput b z,
    physicalTapeReducesTo_trans hG (physicalInterleaveTape_least (hDirect z) hTo)⟩

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

#print axioms InvariantsUniversality.SmoothFiber9416.SteiferActualColumns.actualSteiferNativeRangeCofinality_from_actualDecoder
