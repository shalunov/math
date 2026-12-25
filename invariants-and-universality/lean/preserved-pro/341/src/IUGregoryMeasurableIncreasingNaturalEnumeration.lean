import IUGregoryActualGuardedTreeFirstNat
import Mathlib.Data.Nat.Nth
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

namespace InvariantsUniversality.GregoryFragment
open Set Function MeasureTheory
open InvariantsUniversality.OpenJoining1042.GuardedTrees (firstNat firstNat_spec firstNat_eq_iff)
open scoped Classical

/-- The true increasing enumeration of a pointwise infinite subset of
the naturals has measurable coordinates. The n-th read uses only
countably many tests of earlier literal readings, never a selector
on a space of countable subsets. -/
theorem measurable_nth_infinite_family {X : Type*} [MeasurableSpace X]
    (P : X → ℕ → Prop) (mP : ∀ k, MeasurableSet {x | P x k})
    (infP : ∀ x, (Set.ofPred (P x)).Infinite) (n : ℕ) :
    Measurable (fun x => Nat.nth (P x) n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let step (x : X) (j : ℕ) := P x j ∧ ∀ k : ℕ, k < n → Nat.nth (P x) k < j
    have Mstep (j : ℕ) : MeasurableSet {x | step x j} := by
      apply (mP j).inter
      have eq : {x | ∀ k : ℕ, k < n → Nat.nth (P x) k < j} =
          ⋂ k : ℕ, {x | k < n → Nat.nth (P x) k < j} := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter]
      change MeasurableSet {x | ∀ k : ℕ, k < n → Nat.nth (P x) k < j}
      rw [eq]
      refine MeasurableSet.iInter fun k => ?_
      by_cases H : k < n
      · simpa only [H, true_implies] using measurableSet_lt (ih k H) (measurable_const (a := j))
      · simp [H]
    have E (x : X) : Nat.nth (P x) n = firstNat (step x) := by
      have least := Nat.isLeast_nth_of_infinite (infP x) n
      have present : step x (Nat.nth (P x) n) := least.1
      have existsStep : ∃ j, step x j := ⟨_, present⟩
      apply le_antisymm (least.2 (firstNat_spec existsStep))
      by_contra! notle
      rcases (firstNat_eq_iff (step x) _).mp rfl with ⟨_, min⟩ | ⟨none, _⟩
      · exact min _ notle present
      · exact none _ present
    refine measurable_to_countable' fun j => ?_
    have eq : {x | Nat.nth (P x) n = j} =
        {x | step x j} ∩ ⋂ k : ℕ, {x | k < j → ¬ step x k} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, E, firstNat_eq_iff]
      constructor
      · rintro (h | ⟨none, _⟩)
        · exact h
        · exact (none _ (Nat.isLeast_nth_of_infinite (infP x) n).1).elim
      · exact Or.inl
    change MeasurableSet {x | Nat.nth (P x) n = j}
    rw [eq]
    refine (Mstep j).inter (MeasurableSet.iInter fun k => ?_)
    by_cases H : k < j
    · simp only [H, true_implies]
      exact (Mstep k).compl
    · simp [H]

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.measurable_nth_infinite_family
