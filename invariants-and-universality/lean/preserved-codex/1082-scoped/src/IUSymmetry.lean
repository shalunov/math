import IUPullback
import IU1071Corrected

/-!
## The two kinds of symmetry used by the finite decoder

The arithmetic address and the initial mask are the actual functions
of the imported decoder. Their recursive descriptions supply ground codes.
-/

noncomputable section
namespace IU1082

open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter4.Eggleston (cantorBitXor)

def flipBits (d : Cantor) (i : ℕ) : Code :=
  if d i then .neg (.bit i) else .bit i

/-- A fixed arithmetic replacement on ω, with one set parameter. -/
def polarities (D : ZFSet.{0}) : ZFSet.{0} := by
  classical
  exact graph (fun i => if nat i ∈ D then ZFSet.pair (nat 0) (nat i) else nat i)

theorem polarities_real (d : Cantor) :
    polarities (real d) = graph (fun i => (flipBits d i).raw) := by
  classical
  unfold polarities
  apply congrArg graph
  funext i
  cases h : d i <;> simp [flipBits, h, mem_real, Code.raw]

/-- Specific arithmetic and recursion instances used in the source model.
Permutation codes are literally the graphs of recursive numerical functions.
Relative bit comprehension and a single replacement produce flip codes. -/
structure Symmetry (M : ZFSet.{0}) : Prop extends PullbackClosure M where
  recursive : ∀ f : ℕ → ℕ, ActualTotalRecursiveIn ∅ f →
    graph (fun i => nat (f i)) ∈ M
  relative : ∀ b d : Cantor, real b ∈ M →
    ActualTotalRecursiveIn {physicalTapeOracle b} (fun i => (d i).toNat) → real d ∈ M
  negate : ∀ D ∈ M, polarities D ∈ M

variable {M : ZFSet.{0}}

/-- Ordinary topological reindexing, with its exact inverse. -/
def reindexHomeo (e : Equiv.Perm ℕ) : Cantor ≃ₜ Cantor where
  toFun := physicalTapePermute e
  invFun := physicalTapePermute e.symm
  left_inv x := by funext i; simp [physicalTapePermute]
  right_inv x := by funext i; simp [physicalTapePermute]
  continuous_toFun := continuous_pi fun i => continuous_apply (e i)
  continuous_invFun := continuous_pi fun i => continuous_apply (e.symm i)

theorem continuous_physicalMask (b : Cantor) :
    Continuous (physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b)) := by
  let d := physicalRowMaskTape physicalArithmeticAddress (physicalRosterInitialMask b)
  exact continuous_pi fun i =>
    (continuous_of_discreteTopology (f := cantorBitXor (d i))).comp (continuous_apply i)

def maskHomeo (b : Cantor) : Cantor ≃ₜ Cantor where
  toFun := physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b)
  invFun := physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b)
  left_inv := physicalRosterMask_selfInverse _ _
  right_inv := physicalRosterMask_selfInverse _ _
  continuous_toFun := continuous_physicalMask b
  continuous_invFun := continuous_physicalMask b

/-- Only the one ground real is used to compute the flip tape. -/
theorem recursive_mask_bits (b : Cantor) :
    ActualTotalRecursiveIn {physicalTapeOracle b} (fun i =>
      (physicalRowMaskTape physicalArithmeticAddress (physicalRosterInitialMask b) i).toNat) := by
  have hb : ActualTotalRecursiveIn {physicalTapeOracle b} (fun n => (b n).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have he : (fun i =>
      (physicalRowMaskTape physicalArithmeticAddress (physicalRosterInitialMask b) i).toNat) =
      fun n : ℕ => if n.unpair.1 % 2 = 0 then (b (n.unpair.1 / 2)).toNat else 0 := by
    funext n
    rw [← arithmeticMaskDigit_exact]
    by_cases h : n.unpair.1 % 2 = 0 <;> simp [arithmeticMaskDigit, h]
  rw [he]
  exact ActualTotalRecursiveIn.branchZero
    (ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.modConst (show 0 < 2 by decide))
      ActualTotalRecursiveIn.left)
    (ActualTotalRecursiveIn.comp hb
      (ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.divideConst (show 0 < 2 by decide))
        ActualTotalRecursiveIn.left))
    ActualTotalRecursiveIn.zero

/-- The numerical permutation actually used on the source coordinates. -/
def childPerm (s : PhysicalLetter) : Equiv.Perm ℕ :=
  physicalAddressReindex physicalArithmeticAddress
    (physicalRowAddress.trans (physicalColumnAddress (physicalLetterGenerator s)))

theorem child_coordinate (s : PhysicalLetter) (x : Cantor) (n : ℕ) :
    physicalFreeGroupChild physicalArithmeticAddress s x n = x (childPerm s n) := rfl

theorem child_effective (s : PhysicalLetter) :
    ActualTotalRecursiveIn ∅ (childPerm s) ∧ ActualTotalRecursiveIn ∅ (childPerm s).symm :=
  physicalArithmeticAddress_bitPerm_recursive (O := ∅) s

namespace Symmetry

variable (h : Symmetry M)

include h in
theorem shift_graphs (s : PhysicalLetter) :
    graph (fun i => nat (childPerm s i)) ∈ M ∧
    graph (fun i => nat ((childPerm s).symm i)) ∈ M :=
  ⟨h.recursive _ (child_effective s).1, h.recursive _ (child_effective s).2⟩

theorem reindex_coded (e : Equiv.Perm ℕ) (he : graph (fun i => nat (e i)) ∈ M) :
    CodedBits M (physicalTapePermute e) :=
  ⟨fun i => Code.bit (e i), he, fun _ _ => Iff.rfl⟩

include h in
theorem mask_tape (b : Cantor) (hb : real b ∈ M) :
    real (physicalRowMaskTape physicalArithmeticAddress (physicalRosterInitialMask b)) ∈ M :=
  h.relative b _ hb (recursive_mask_bits b)

include h in
theorem mask_coded (b : Cantor) (hb : real b ∈ M) :
    CodedBits M (physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b)) := by
  let d := physicalRowMaskTape physicalArithmeticAddress (physicalRosterInitialMask b)
  have hg := h.negate _ (h.mask_tape b hb)
  rw [polarities_real] at hg
  refine ⟨flipBits d, hg, ?_⟩
  intro i x
  change x ∈ (flipBits d i).denote ↔ cantorBitXor (d i) (x i) = true
  cases hd : d i <;> simp [flipBits, hd, Code.denote, cantorBitXor]

/-- The decoder's arithmetic address fixes the permutation, including the row increment. -/
def childMap (h : Symmetry M) (s : PhysicalLetter) : GroundHomeo M :=
  let e := childPerm s
  let he := h.shift_graphs s
  ⟨reindexHomeo e, reindex_coded e he.1, reindex_coded e.symm he.2,
    physicalTapePermute_preserves e, physicalTapePermute_preserves e.symm⟩

def maskMap (h : Symmetry M) (b : Cantor) (hb : real b ∈ M) : GroundHomeo M :=
  ⟨maskHomeo b, h.mask_coded b hb, h.mask_coded b hb,
    physicalRosterMask_preserves _ _, physicalRosterMask_preserves _ _⟩

include h in
theorem child (A : RandomModel M) (s : PhysicalLetter) {w : Cantor} (hw : w ∈ R M) :
    physicalFreeGroupChild physicalArithmeticAddress s w ∈ R M ∧
      A.ext w = A.ext (physicalFreeGroupChild physicalArithmeticAddress s w) :=
  h.toPullbackClosure.invariant A (h.childMap s) hw

include h in
theorem mask (A : RandomModel M) (b : Cantor) (hb : real b ∈ M)
    {w : Cantor} (hw : w ∈ R M) :
    physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b) w ∈ R M ∧
      A.ext w = A.ext (physicalRosterMask physicalArithmeticAddress (physicalRosterInitialMask b) w) :=
  h.toPullbackClosure.invariant A (h.maskMap b hb) hw

end Symmetry

end IU1082
