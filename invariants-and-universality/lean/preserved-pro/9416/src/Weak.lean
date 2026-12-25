import Native
import FreeTwo
import Lean.Elab.Tactic.Omega

/-! An independent literal weak address for the binary F₂ shift.
Natural tape coordinates name all raw signed words, including repetitions
of the same free-group element. A fixed translate therefore only has to
prepend a raw word; it does not have to compute a reduced normal form. -/

open Set Function MeasureTheory
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416

def rawWeakLetterIndex (a : Fin 2 × Bool) : ℕ :=
  if a.2 then a.1.val else a.1.val + 2

def rawWeakLetterAt (n : ℕ) : Fin 2 × Bool :=
  (⟨n % 2, Nat.mod_lt n (by decide)⟩, decide (n < 2))

theorem rawWeakLetterAt_index (a : Fin 2 × Bool) :
    rawWeakLetterAt (rawWeakLetterIndex a) = a := by
  obtain ⟨i,b⟩ := a
  cases b with
  | false =>
    refine Prod.ext (Fin.ext ?_) ?_
    · change (i.val + 2) % 2 = i.val
      have hi := i.isLt
      omega
    · change decide (i.val + 2 < 2) = false
      exact decide_eq_false (by omega)
  | true =>
    refine Prod.ext (Fin.ext ?_) ?_
    · change i.val % 2 = i.val
      exact Nat.mod_eq_of_lt i.isLt
    · change decide (i.val < 2) = true
      exact decide_eq_true i.isLt

def rawWeakWordAt (n : ℕ) : List (Fin 2 × Bool) :=
  match n with
  | 0 => []
  | q+1 => rawWeakLetterAt q.unpair.1 :: rawWeakWordAt q.unpair.2
termination_by n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le q)

theorem rawWeakWordAt_push (a : Fin 2 × Bool) (n : ℕ) :
    rawWeakWordAt (Nat.pair (rawWeakLetterIndex a) n).succ = a :: rawWeakWordAt n := by
  conv =>
    lhs
    rw [rawWeakWordAt]
  simp only [Nat.unpair_pair, rawWeakLetterAt_index]

def rawWeakWordPrepend : List (Fin 2 × Bool) → ℕ → ℕ
  | [], n => n
  | a :: w, n => (Nat.pair (rawWeakLetterIndex a) (rawWeakWordPrepend w n)).succ

theorem rawWeakWordAt_prepend (w : List (Fin 2 × Bool)) (n : ℕ) :
    rawWeakWordAt (rawWeakWordPrepend w n) = w ++ rawWeakWordAt n := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change rawWeakWordAt (Nat.pair (rawWeakLetterIndex a) (rawWeakWordPrepend w n)).succ =
      a :: (w ++ rawWeakWordAt n)
    rw [rawWeakWordAt_push, ih]

theorem rawWeakWordAt_surjective : Surjective rawWeakWordAt := by
  intro w
  refine ⟨rawWeakWordPrepend w 0, ?_⟩
  rw [rawWeakWordAt_prepend]
  simp only [rawWeakWordAt, List.append_nil]

theorem rawWeakWordPrepend_native {O : Set (ℕ → Part ℕ)} (w : List (Fin 2 × Bool)) :
    ActualTotalRecursiveIn O (rawWeakWordPrepend w) := by
  induction w with
  | nil => exact ActualTotalRecursiveIn.id
  | cons a w ih =>
    exact ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ
      (ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const (rawWeakLetterIndex a)) ih)

private theorem rawWeakFreeTwoMk_surjective :
    Surjective (FreeGroup.mk : List (Fin 2 × Bool) → FreeTwo) := by
  rintro ⟨w⟩
  exact ⟨w, rfl⟩

def rawWeakFreeTwoTape (x : FreeTwoNames) : Tape :=
  fun n => x (FreeGroup.mk (rawWeakWordAt n))

theorem rawWeakFreeTwoTape_measurable : Measurable rawWeakFreeTwoTape :=
  measurable_pi_iff.mpr (fun n => measurable_pi_apply (FreeGroup.mk (rawWeakWordAt n)))

theorem rawWeakFreeTwoTape_injective : Injective rawWeakFreeTwoTape := by
  intro x y h
  funext g
  obtain ⟨w,rfl⟩ := rawWeakFreeTwoMk_surjective g
  obtain ⟨n,hn⟩ := rawWeakWordAt_surjective w
  have hRead := congrFun h n
  change x (FreeGroup.mk (rawWeakWordAt n)) = y (FreeGroup.mk (rawWeakWordAt n)) at hRead
  rwa [hn] at hRead

theorem rawWeakFreeTwoTape_leftInput_reduces (g : FreeTwo) (x : FreeTwoNames) :
    physicalTapeReducesTo (rawWeakFreeTwoTape (freeTwoLeftInput g x)) (rawWeakFreeTwoTape x) := by
  obtain ⟨w,rfl⟩ := rawWeakFreeTwoMk_surjective g
  let O : Set (ℕ → Part ℕ) := {physicalTapeOracle (rawWeakFreeTwoTape x)}
  have hRead : ActualTotalRecursiveIn O (fun n => (rawWeakFreeTwoTape x n).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  have hPrepend : ActualTotalRecursiveIn O (rawWeakWordPrepend w) :=
    rawWeakWordPrepend_native w
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp hRead hPrepend)
  intro n
  change Part.some ((x (FreeGroup.mk (rawWeakWordAt (rawWeakWordPrepend w n)))).toNat) =
    Part.some ((x (FreeGroup.mk w * FreeGroup.mk (rawWeakWordAt n))).toNat)
  rw [rawWeakWordAt_prepend, FreeGroup.mul_mk]

theorem rawWeakFreeTwoTape_is_actual_turing_hom (x y : FreeTwoNames)
    (hxy : freeTwoShiftOrbit x y) :
    actualTapeDegreeSame (rawWeakFreeTwoTape x) (rawWeakFreeTwoTape y) := by
  obtain ⟨g,rfl⟩ := hxy
  have hInv : freeTwoLeftInput g⁻¹ (freeTwoLeftInput g x) = x := by
    funext k
    simp only [freeTwoLeftInput, ← mul_assoc, mul_inv_cancel, one_mul]
  have hBack := rawWeakFreeTwoTape_leftInput_reduces g⁻¹ (freeTwoLeftInput g x)
  rw [hInv] at hBack
  exact ⟨hBack, rawWeakFreeTwoTape_leftInput_reduces g x⟩

theorem exists_literal_freeTwo_nativeWeakAddress :
    ∃ ρ : FreeTwoNames → Tape, Measurable ρ ∧ Injective ρ ∧
      ∀ x y, freeTwoShiftOrbit x y → actualTapeDegreeSame (ρ x) (ρ y) :=
  ⟨rawWeakFreeTwoTape, rawWeakFreeTwoTape_measurable, rawWeakFreeTwoTape_injective,
    rawWeakFreeTwoTape_is_actual_turing_hom⟩

end InvariantsUniversality.SmoothFiber9416

#print axioms InvariantsUniversality.SmoothFiber9416.rawWeakWordAt_surjective
#print axioms InvariantsUniversality.SmoothFiber9416.rawWeakWordPrepend_native
#print axioms InvariantsUniversality.SmoothFiber9416.rawWeakFreeTwoTape_measurable
#print axioms InvariantsUniversality.SmoothFiber9416.rawWeakFreeTwoTape_injective
#print axioms InvariantsUniversality.SmoothFiber9416.rawWeakFreeTwoTape_leftInput_reduces
#print axioms InvariantsUniversality.SmoothFiber9416.rawWeakFreeTwoTape_is_actual_turing_hom
#print axioms InvariantsUniversality.SmoothFiber9416.exists_literal_freeTwo_nativeWeakAddress
