import Steifer.HistoricalEnvelope
import Steifer.PhysicalDecoder
import Steifer.Columns
import Manthe.Joins

open Set Function MeasureTheory Part
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.SmoothFiber9416.SharpUpper
open scoped ENNReal

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

def steiferActualParentBad (b : Tape) (U : Set LogicalColumnTape) (m : ℕ) : Set LogicalColumnTape :=
  U ∪ actualSteiferLogicalFlip b m ⁻¹' U

/-- Use the two-record machine on the two tagged tapes. Each surviving child
supplies a pair of actual computations of the same program on its parents. -/
theorem steiferDecoder_correct_outside_historicalEnvelope (Q : Expr) (D : LogicalColumnTape → Tape)
    (b : Tape) (U : Set LogicalColumnTape)
    (hLead : ∀ z, D z 0=z (0,0))
    (hQ : ∀ z∉U, ∀ (i : Fin 64) (j : ℕ), Evaluates (physicalTapeNumericValues (D z)) Q
      (Nat.pair i.val j) (D (logicalShuffledChild i z) j).toNat) :
    ∀ n m z, z ∉ rosterDecoderFailure Nat.succ logicalShuffledChild (steiferActualParentBad b U) n m →
      ∀ j≤n, CertifiedTwoRecordBit Q j (physicalTapeNumericValues (D z))
        (physicalTapeNumericValues (D (actualSteiferLogicalFlip b m z))) (b (m+j)) := by
  classical
  have h0 (m : ℕ) (z : LogicalColumnTape) :
      CertifiedTwoRecordBit Q 0 (physicalTapeNumericValues (D z))
        (physicalTapeNumericValues (D (actualSteiferLogicalFlip b m z))) (b (m+0)) := by
    rw [CertifiedTwoRecordBit]
    refine ⟨D z 0,D (actualSteiferLogicalFlip b m z) 0,rfl,rfl,?_⟩
    rw [hLead z,hLead (actualSteiferLogicalFlip b m z),actualSteiferLogicalFlip_atRowZero]
    cases b m <;> cases z (0,0) <;> rfl
  intro n
  induction n with
  | zero =>
    intro m z _ j hj
    have hEq : j=0 := by omega
    subst j
    exact h0 m z
  | succ n ih =>
    intro m z hOut j hj
    cases j with
    | zero => exact h0 m z
    | succ j =>
      let A := rosterDecoderFailure Nat.succ logicalShuffledChild (steiferActualParentBad b U) n (m+1)
      change z ∉ steiferActualParentBad b U m ∪ rosterHeavy logicalShuffledChild A at hOut
      have h1 : z∉U := fun hz => hOut (Or.inl (Or.inl hz))
      have h2 : actualSteiferLogicalFlip b m z∉U := fun hz => hOut (Or.inl (Or.inr hz))
      let bad : Finset (Fin 64) := Finset.univ.filter fun i => logicalShuffledChild i z ∈ A
      let good : Finset (Fin 64) := Finset.univ.filter fun i => logicalShuffledChild i z ∉ A
      have hBad : ¬32≤bad.card := fun hz => hOut (Or.inr hz)
      have hSum : bad.card+good.card=64 := by
        simpa only [bad,good,Finset.card_univ,Fintype.card_fin] using
          (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 64)))
            (fun i => logicalShuffledChild i z ∈ A))
      have hGood : 33≤good.card := by omega
      let uChild (i : Fin 64) := D (logicalShuffledChild i z)
      let vChild (i : Fin 64) := D (actualSteiferLogicalFlip b (m+1) (logicalShuffledChild i z))
      rw [CertifiedTwoRecordBit]
      apply hGood.trans
      apply Finset.card_le_card
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,physicalTapeNumericValues (uChild i),
        physicalTapeNumericValues (vChild i),hQ z h1 i,?_,?_⟩
      · intro k
        simpa only [vChild,actualSteiferLogicalFlip_shift,physicalTapeNumericValues] using hQ _ h2 i k
      · rw [show m+(j+1) = m+1+j by omega]
        exact ih (m+1) (logicalShuffledChild i z) (Finset.mem_filter.mp hi).2 j (by omega)

/-- Both input records come from projections of exactly one physical tape. -/
theorem pairedRecordReduction (Q : Expr) (D : LogicalColumnTape → Tape)
    (b : Tape) (U : Set LogicalColumnTape)
    (hLead : ∀ z, D z 0=z (0,0))
    (hQ : ∀ z∉U, ∀ (i : Fin 64) (j : ℕ), Evaluates (physicalTapeNumericValues (D z)) Q
      (Nat.pair i.val j) (D (logicalShuffledChild i z) j).toNat) :
    ∀ z, (∀ j, z ∉ rosterDecoderFailure Nat.succ logicalShuffledChild (steiferActualParentBad b U) j 0) →
      physicalTapeReducesTo b (physicalInterleaveTape (D z) (D (actualSteiferLogicalFlip b 0 z))) := by
  intro z h
  let d := D (actualSteiferLogicalFlip b 0 z)
  let O := ({physicalTapeOracle (physicalInterleaveTape (D z) d)} : Set (ℕ →. ℕ))
  apply twoRecordTarget_computable_from_one_actual_oracle Q (physicalTapeNumericValues (D z))
    (physicalTapeNumericValues d) b O (physicalInterleaveTape_left_reduces _ _)
    (physicalInterleaveTape_right_reduces _ _)
  intro j
  simpa only [Nat.zero_add] using steiferDecoder_correct_outside_historicalEnvelope
    Q D b U hLead hQ j 0 z (h j) j (Nat.le_refl j)

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

#print axioms InvariantsUniversality.SmoothFiber9416.SteiferActualColumns.pairedRecordReduction
