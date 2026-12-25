import Steifer.Columns
import Manthe.Joins

open Set Function Part
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns
noncomputable section

/-- The raw address of a column is a finite word in forward and inverse
shuffles applied to a rational. Tag 128 carries a literal rational.
Every natural number has a reading, including noncanonical addresses. -/
def readColumn : ℕ → ℚ
  | 0 => 0
  | a+1 =>
    if h : a.unpair.1 < 64 then
      affineEquiv ⟨a.unpair.1,h⟩ (readColumn a.unpair.2)
    else if k : a.unpair.1 - 64 < 64 then
      (affineEquiv ⟨a.unpair.1 - 64,k⟩).symm (readColumn a.unpair.2)
    else (Encodable.decode (α := ℚ) a.unpair.2).getD 0
termination_by n => n
decreasing_by all_goals exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

private theorem readColumn_pos (i : Fin 64) (a : ℕ) :
    readColumn (Nat.pair i.val a + 1) = affineEquiv i (readColumn a) := by
  rw [readColumn]
  simp only [Nat.unpair_pair,dite_eq_left i.isLt]

private theorem readColumn_neg (i : Fin 64) (a : ℕ) :
    readColumn (Nat.pair (i.val+64) a + 1) = (affineEquiv i).symm (readColumn a) := by
  rw [readColumn]
  simp [i.isLt]

private theorem readColumn_literal (x : ℚ) :
    readColumn (Nat.pair 128 (Encodable.encode x) + 1) = x := by
  rw [readColumn]
  simp

def chartIndex (n : ℕ) : LogicalColumnAddress :=
  ((n.unpair.1.unpair.1:ℤ) - (n.unpair.1.unpair.2:ℤ),readColumn n.unpair.2)

theorem chartIndex_surjective : Surjective chartIndex := by
  rintro ⟨k,x⟩
  refine ⟨Nat.pair (Nat.pair k.toNat (-k).toNat) (Nat.pair 128 (Encodable.encode x) + 1),?_⟩
  simp only [chartIndex,Nat.unpair_pair,readColumn_literal,Prod.mk.injEq]
  exact ⟨by omega,True.intro⟩

def readChart (z : LogicalColumnTape) : Tape := z ∘ chartIndex

theorem readChart_measurable : Measurable readChart :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (chartIndex n)

theorem readChart_injective : Injective readChart := by
  intro x y h
  funext p
  obtain ⟨n,rfl⟩ := chartIndex_surjective p
  exact congrFun h n

private theorem chartReaddress (z w : LogicalColumnTape) (f : ℕ → ℕ)
    (hf : ActualTotalRecursiveIn {physicalTapeOracle (readChart w)} f)
    (h : ∀ n, readChart z n = readChart w (f n)) :
    physicalTapeReducesTo (readChart z) (readChart w) := by
  have hw : ActualTotalRecursiveIn {physicalTapeOracle (readChart w)}
      (fun k => (readChart w k).toNat) := Nat.RecursiveIn.oracle _ rfl
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp hw hf)
  intro n
  simp only [Function.comp_apply,physicalTapeOracle,h]

private theorem shuffle_apply (i : Fin 64) (p : LogicalColumnAddress) :
    steiferColumnAddressShuffle i p = (p.1 + 1,affineEquiv i p.2) := rfl

open ActualTotalRecursiveIn in
theorem physicalLogicalShuffle_sameDegree (i : Fin 64) (z : LogicalColumnTape) :
    actualTapeDegreeSame (readChart z) (readChart (logicalShuffledChild i z)) := by
  constructor
  · apply chartReaddress z (logicalShuffledChild i z)
      (fun n => Nat.pair (Nat.pair n.unpair.1.unpair.1 (n.unpair.1.unpair.2+1))
        (Nat.pair (i.val+64) n.unpair.2 + 1))
    · exact pair (pair (comp left left) (comp succ (comp right left))) (comp succ (pair (const _) right))
    intro n
    simp only [readChart,logicalShuffledChild,logicalHaarCoordinateReindex,Function.comp_apply,
      shuffle_apply,chartIndex,Nat.unpair_pair,readColumn_neg,Equiv.apply_symm_apply]
    apply congrArg z
    exact Prod.ext (by dsimp only; omega) rfl
  · apply chartReaddress (logicalShuffledChild i z) z
      (fun n => Nat.pair (Nat.pair (n.unpair.1.unpair.1+1) n.unpair.1.unpair.2)
        (Nat.pair i.val n.unpair.2 + 1))
    · exact pair (pair (comp succ (comp left left)) (comp right left)) (comp succ (pair (const _) right))
    intro n
    simp only [readChart,logicalShuffledChild,logicalHaarCoordinateReindex,Function.comp_apply,
      shuffle_apply,chartIndex,Nat.unpair_pair,readColumn_pos]
    apply congrArg z
    exact Prod.ext (by dsimp only; omega) rfl

private def flipBit (b : Tape) (m n : ℕ) : Bool :=
  if 0 ≤ (m:ℤ) + (chartIndex n).1 then b ((m:ℤ) + (chartIndex n).1).toNat else false

open ActualTotalRecursiveIn in
private theorem flipBit_native {O : Set (ℕ → Part ℕ)} (b : Tape) (m : ℕ)
    (hb : ActualTotalRecursiveIn O (fun n => (b n).toNat)) :
    ActualTotalRecursiveIn O (fun n => (flipBit b m n).toNat) := by
  have hA : ActualTotalRecursiveIn O (fun n => m + n.unpair.1.unpair.1) :=
    sum (const m) (comp left left)
  have hB : ActualTotalRecursiveIn O (fun n => n.unpair.1.unpair.2) := comp right left
  apply nativeRecursiveIn_pointwise_eq (branchZero (lessThan hA hB) (comp hb (diff hA hB)) zero)
  intro n
  simp only [flipBit,Function.comp_apply,chartIndex]
  by_cases h : m + n.unpair.1.unpair.1 < n.unpair.1.unpair.2
  · have e : ¬0 ≤ (m:ℤ) + ((n.unpair.1.unpair.1:ℤ) - n.unpair.1.unpair.2) := by omega
    simp [h,e]
  · have e : 0 ≤ (m:ℤ) + ((n.unpair.1.unpair.1:ℤ) - n.unpair.1.unpair.2) := by omega
    have k : ((m:ℤ) + ((n.unpair.1.unpair.1:ℤ) - n.unpair.1.unpair.2)).toNat =
        m + n.unpair.1.unpair.1 - n.unpair.1.unpair.2 := by omega
    simp [h,e,k]

private theorem physicalLogicalDisplacedFlip_le (b : Tape) (m : ℕ) (z : LogicalColumnTape) :
    physicalTapeReducesTo (physicalInterleaveTape b (readChart (actualSteiferLogicalFlip b m z)))
      (physicalInterleaveTape b (readChart z)) := by
  let O : Set (ℕ → Part ℕ) := {physicalTapeOracle (physicalInterleaveTape b (readChart z))}
  have hb : ActualTotalRecursiveIn O (fun n => (b n).toNat) :=
    physicalInterleaveTape_left_reduces b (readChart z)
  have hz : ActualTotalRecursiveIn O (fun n => (readChart z n).toNat) :=
    physicalInterleaveTape_right_reduces b (readChart z)
  apply physicalInterleaveTape_least (physicalInterleaveTape_left_reduces _ _)
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero (flipBit_native b m hb)
    hz (ActualTotalRecursiveIn.diff (ActualTotalRecursiveIn.const 1) hz))
  intro n
  change Part.some (if (flipBit b m n).toNat=0 then (readChart z n).toNat else 1-(readChart z n).toNat) =
    Part.some (Bool.xor (readChart z n) (flipBit b m n)).toNat
  cases readChart z n <;> cases flipBit b m n <;> rfl

theorem physicalLogicalDisplacedFlip_sameDegree (b : Tape) (m : ℕ) (z : LogicalColumnTape) :
    actualTapeDegreeSame (physicalInterleaveTape b (readChart z))
      (physicalInterleaveTape b (readChart (actualSteiferLogicalFlip b m z))) := by
  have h : actualSteiferLogicalFlip b m (actualSteiferLogicalFlip b m z) = z := by
    funext p
    simp [actualSteiferLogicalFlip]
  refine ⟨?_,physicalLogicalDisplacedFlip_le b m z⟩
  have h' := physicalLogicalDisplacedFlip_le b m (actualSteiferLogicalFlip b m z)
  rwa [h] at h'

end
end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns
#print axioms InvariantsUniversality.SmoothFiber9416.SteiferActualColumns.physicalLogicalDisplacedFlip_sameDegree
#print axioms InvariantsUniversality.SmoothFiber9416.SteiferActualColumns.physicalLogicalShuffle_sameDegree
