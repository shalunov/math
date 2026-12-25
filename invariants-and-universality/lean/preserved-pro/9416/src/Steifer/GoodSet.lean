import Steifer.Certified
import Steifer.Contraction
import Mathlib.Tactic.NormNum

open Set Function MeasureTheory Part
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.SmoothFiber9416.SharpUpper
open scoped ENNReal

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

theorem steiferRosterHeavy_is_logicalThirtyTwoHits (A : Set LogicalColumnTape) :
    rosterHeavy logicalShuffledChild A = logicalThirtyTwoHits A := by
  classical
  ext z
  change (32≤childOccupancy logicalShuffledChild A z) ↔
    32≤countActualLogicalChildren A z
  unfold childOccupancy countActualLogicalChildren
  rfl

theorem steiferLogicalEnvelope_contraction (A : Set LogicalColumnTape) (mA : MeasurableSet A)
    (hA : actualLogicalHaar A≤1/8) :
    actualLogicalHaar (rosterHeavy logicalShuffledChild A)≤actualLogicalHaar A/2 := by
  have hDen : actualLogicalHaar.real A≤1/8 := by
    change (actualLogicalHaar A).toReal ≤ 1/8
    have hh := ENNReal.toReal_le_toReal (measure_ne_top actualLogicalHaar A)
      (ENNReal.div_ne_top ENNReal.one_ne_top (by simp) : (1/8 : ℝ≥0∞) ≠ ∞)
    simpa only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] using hh.mpr hA
  have hB := actualSteiferBorelThirtyTwoContraction A mA hDen
  rw [steiferRosterHeavy_is_logicalThirtyTwoHits]
  apply (ENNReal.toReal_le_toReal (measure_ne_top actualLogicalHaar _)
    (ENNReal.div_ne_top (measure_ne_top actualLogicalHaar A) (by simp))).mp
  simpa only [measureReal_def,ENNReal.toReal_div,ENNReal.toReal_ofNat] using hB

theorem steiferActualParentBad_measurable (b : Tape) (U : Set LogicalColumnTape)
    (mU : MeasurableSet U) (m : ℕ) :
    MeasurableSet (steiferActualParentBad b U m) :=
  mU.union (mU.preimage (actualSteiferLogicalFlip_measurable b m))

theorem steiferActualParentBad_budget (b : Tape) (U : Set LogicalColumnTape) (mU : MeasurableSet U)
    (hU : actualLogicalHaar.real U < 1/64) (m : ℕ) :
    actualLogicalHaar (steiferActualParentBad b U m) ≤ 2*(1/64 : ℝ≥0∞) := by
  have h₀ : actualLogicalHaar U≤(1/64 : ℝ≥0∞) := by
    apply (ENNReal.toReal_le_toReal (measure_ne_top actualLogicalHaar U)
      (ENNReal.div_ne_top ENNReal.one_ne_top (by simp))).mp
    simpa only [measureReal_def,ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat] using hU.le
  have hFlip : actualLogicalHaar (actualSteiferLogicalFlip b m ⁻¹' U)=actualLogicalHaar U := by
    rw [← Measure.map_apply (actualSteiferLogicalFlip_measurable b m) mU,actualLogicalHaar_rowMask_preserves]
  unfold steiferActualParentBad
  refine (measure_union_le U (actualSteiferLogicalFlip b m ⁻¹' U)).trans ?_
  rw [hFlip,two_mul]
  exact add_le_add h₀ h₀

theorem actualSteiferLogicalChart_large_goodSet (Q : Expr) (D : LogicalColumnTape → Tape)
    (b : Tape) (U : Set LogicalColumnTape) (mU : MeasurableSet U)
    (hU : actualLogicalHaar.real U<1/64) (hLead : ∀ z, D z 0=z (0,0))
    (hQ : ∀ z∉U, ∀ (i : Fin 64) (j : ℕ), Evaluates (physicalTapeNumericValues (D z)) Q
      (Nat.pair i.val j) (D (logicalShuffledChild i z) j).toNat) :
    ∃ E : Set LogicalColumnTape, MeasurableSet E ∧ actualLogicalHaar E≤1/16 ∧
      ∀ z∉E, physicalTapeReducesTo b (physicalInterleaveTape (D z) (D (actualSteiferLogicalFlip b 0 z))) := by
  have hm (i : Fin 64) : Measurable (logicalShuffledChild i) :=
    logicalHaarCoordinateReindex_measurable (steiferColumnAddressShuffle i)
  let P := steiferActualParentBad b U
  let E (n : ℕ) := rosterDecoderFailure Nat.succ logicalShuffledChild P n 0
  have h4Finite : (4 * (1/64 : ℝ≥0∞)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.div_ne_top ENNReal.one_ne_top (by simp))
  have hδ : 4 * (1/64 : ℝ≥0∞) ≤ 1/8 := by
    apply (ENNReal.toReal_le_toReal h4Finite
      (ENNReal.div_ne_top ENNReal.one_ne_top (by simp))).mp
    norm_num only [ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hCap : 4 * (1/64 : ℝ≥0∞) ≤ 1/16 := by
    apply (ENNReal.toReal_le_toReal h4Finite
      (ENNReal.div_ne_top ENNReal.one_ne_top (by simp))).mp
    norm_num only [ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hMeasure := rosterDecoderFailure_budget Nat.succ logicalShuffledChild P hm
    (steiferActualParentBad_measurable b U mU) actualLogicalHaar (δ := 1/64) hδ
    (steiferActualParentBad_budget b U mU hU) steiferLogicalEnvelope_contraction 0
  refine ⟨⋃ n, E n,MeasurableSet.iUnion (fun n => rosterDecoderFailure_measurable Nat.succ
    logicalShuffledChild P hm (steiferActualParentBad_measurable b U mU) n 0),?_,?_⟩
  · exact hMeasure.trans hCap
  · intro z hz
    exact pairedRecordReduction Q D b U hLead hQ z
      (fun j hj => hz (Set.mem_iUnion.mpr ⟨j,hj⟩))

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

#print axioms InvariantsUniversality.SmoothFiber9416.SteiferActualColumns.actualSteiferLogicalChart_large_goodSet
