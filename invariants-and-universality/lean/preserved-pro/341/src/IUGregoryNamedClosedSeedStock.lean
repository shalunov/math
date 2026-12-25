import IUGregoryNamedAttachStock

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment
namespace NamedCommitment
variable {D : Type u} {P : SubformulaFragment} {red : TapeReduct.{u}} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P red R Legal

/-- Start directly with the actual closed admissible seed. No new
tautology or name is part of width zero. -/
def closedSeed (Γ : Set (Formula 0)) (hLegal : Legal 0 Γ)
    (hAccept : AcceptableCommitment P red R Γ Fin.elim0) : State where
  width := 0
  names := Fin.elim0
  theory := Γ
  legal := hLegal
  acceptable := hAccept
  exactNames := fun _ _ _ _ i=>Fin.elim0 i

theorem begin_with_one_old_name (Γ : Set (Formula 0)) (hLegal : Legal 0 Γ)
    (hAccept : AcceptableCommitment P red R Γ Fin.elim0) (a : D)
    (hAll : ∀ p∈P.formulas 1,p.allOne∈P.formulas 0)
    (hAdvance : Legal 1
      (insert (Formula.nameEqualityDiagram (Fin.snoc Fin.elim0 a))
        (theoryWithFreshType Γ ∅)))
    (hImp : ∀ q∈P.formulas 1,
      (Formula.nameEqualityDiagram (Fin.snoc Fin.elim0 a)).gImp q ∈ P.formulas 1) :
    ∃ A : State, A.Refines (closedSeed Γ hLegal hAccept) ∧ 0<A.width := by
  let start : State := closedSeed Γ hLegal hAccept
  have h := acceptable_adds_arbitrary_old_name P red R Γ Fin.elim0 a hAccept hAll
  refine ⟨start.attach a ∅ h hAdvance hImp,start.attach_refines a ∅ h hAdvance hImp,?_⟩
  change 0 < 1
  exact Nat.zero_lt_succ 0

/-- Keeping one rooted stage at the final model preserves every
initial closed sentence, not just a finite selection of them. -/
theorem reads_closedSeed {Γ : Set (Formula 0)} {hl : Legal 0 Γ}
    {ha : AcceptableCommitment P red R Γ Fin.elim0} {A : State}
    (h : A.Refines (closedSeed Γ hl ha)) {I : RelationTape D}
    (hI : theoryRealizes A.theory I A.names) :
    theoryRealizes Γ I Fin.elim0 := by
  obtain ⟨j,hj,hΓ⟩ := h
  have ht := hΓ D I A.names hI
  change A.names∘j=Fin.elim0 at hj
  exact hj ▸ ht

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.begin_with_one_old_name
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.reads_closedSeed
