import IUGregoryAdmissibleIndexedCommitment

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- A true old-language formula can be added by its exact translation.
This is the old-diagram step needed for the expansion to preserve the
actual relations, and not merely the base sentence theory. -/
theorem acceptable_commits_true_base_test (P : SubformulaFragment) (red : TapeReduct.{u})
    {D : Type u} (R : RelationTape D) {n : ℕ} (Γ : Set (Formula n)) (t : Fin n → D)
    (p translated : Formula n) (ht : p.realize R t)
    (haccept : AcceptableCommitment P red R Γ t)
    (hImp : ∀ q ∈ P.formulas n, p.gImp q ∈ P.formulas n)
    (read : ∀ (E : Type u) (S : RelationTape E) (s : Fin n → E),
      translated.realize S s ↔ p.realize (red E S) s) :
    AcceptableCommitment P red R (insert translated Γ) t := by
  intro q hq hcq
  refine (p.realize_gImp R q t).mp (haccept _ (hImp q hq) ?_) ht
  intro E S s hS
  refine (p.realize_gImp (red E S) q s).mpr (fun htest => hcq E S s (fun l hl => ?_))
  rcases Set.mem_insert_iff.mp hl with e|hl
  · exact e.symm ▸ (read E S s).mpr htest
  · exact hS l hl

/-- Increasing the finite list of available old parameters by any
specified element is safe before imposing new conditions. This lets
the actual schedule enumerate every old name. -/
theorem acceptable_adds_arbitrary_old_name (P : SubformulaFragment) (red : TapeReduct.{u})
    {D : Type u} (R : RelationTape D) {n : ℕ} (Γ : Set (Formula n))
    (t : Fin n → D) (a : D) (haccept : AcceptableCommitment P red R Γ t)
    (hAll : ∀ p ∈ P.formulas (n+1), p.allOne ∈ P.formulas n) :
    AcceptableCommitment P red R (theoryWithFreshType Γ ∅) (Fin.snoc t a) := by
  intro p hp hc
  refine (p.realize_allOne R t).mp (haccept _ (hAll p hp) ?_) a
  intro E S s hS
  refine (p.realize_allOne (red E S) s).mpr (fun b => hc E S _ ?_)
  exact theoryWithFreshType_realizes.mpr ⟨hS,fun q hq => False.elim hq⟩

theorem acceptable_has_provisional_model (P : SubformulaFragment) (red : TapeReduct.{u})
    {D : Type u} (R : RelationTape D) {n : ℕ} (Γ : Set (Formula n))
    (t : Fin n → D) (haccept : AcceptableCommitment P red R Γ t)
    (hFalse : (Formula.truthF (n:=n)).neg ∈ P.formulas n) :
    ∃ (E : Type u) (S : RelationTape E) (s : Fin n → E), theoryRealizes Γ S s := by
  by_contra hn
  have hc : BaseConsequence red Γ (Formula.truthF (n:=n)).neg :=
    fun E S s h => False.elim (hn ⟨E,S,s,h⟩)
  exact (haccept _ hFalse hc) (Formula.realize_truthF R t)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.acceptable_commits_true_base_test
#print axioms InvariantsUniversality.GregoryFragment.acceptable_adds_arbitrary_old_name
#print axioms InvariantsUniversality.GregoryFragment.acceptable_has_provisional_model
