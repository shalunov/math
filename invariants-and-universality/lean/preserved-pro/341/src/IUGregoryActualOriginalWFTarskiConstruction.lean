import IUGregoryActualRawBankDepends
import IUGregoryCanonicalRawTarskiTables

open Set Function
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment

noncomputable def RawBank.truthStep (D : RawBank) (R : RelationTape ℕ)
    (b : ℕ×ℕ) (below : ∀ a, D.Depends a b → (Fin a.1→ℕ) → Bool)
    (t : Fin b.1→ℕ) : Bool := by
  classical
  rcases b with ⟨n,i⟩
  exact match he : D.inst n i with
    | .equal j k => decide (t j=t k)
    | .relation k l e => decide (R k l (t ∘ e))
    | .neg j => decide (¬ below (n,j) (by simp [RawBank.Depends,he]) t=true)
    | .conjunction => decide (∀ j, below (n,D.conjunct n i j)
        (by exact (show D.Depends (n,D.conjunct n i j) (n,i) by
          simpa only [RawBank.Depends,he] using
            (show ∃ k, (n,D.conjunct n i j)=(n,D.conjunct n i k) from ⟨j,rfl⟩))) t=true)
    | .existsOne j => decide (∃ a, below (n+1,j) (by simp [RawBank.Depends,he])
      (Fin.snoc t a)=true)

noncomputable def RawBank.truthOfWF (D : RawBank) (R : RelationTape ℕ)
    (wf : WellFounded D.Depends) : RawTruth :=
  fun n i t => wf.fix (C:=fun b : ℕ×ℕ => (Fin b.1→ℕ) → Bool) (D.truthStep R) (n,i) t

/-- Forward existence of the whole raw truth table, even including all
locally parsed records not in the final fragment. The candidate's
Borel verifier is still merely `validTruth`, without a WF demand. -/
theorem RawBank.truthOfWF_valid (D : RawBank) (R : RelationTape ℕ)
    (wf : WellFounded D.Depends) : D.validTruth R (D.truthOfWF R wf) := by
  intro n i t
  change wf.fix (D.truthStep R) (n,i) t = true ↔ _
  rw [WellFounded.fix_eq]
  simp only [RawBank.truthStep,RawBank.truthOfWF,RawBank.test]
  split <;> simp_all

end InvariantsUniversality.GregoryFragment
