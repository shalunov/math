import IUGregoryExistingOriginalRecordSubformulaStock
import IUGregoryLiteralUnaryRecordProjectionStock

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

theorem Formula.bitProjection_relation_atom_or_false {n k : ℕ} (l : ℕ) (e : Fin k→Fin n) :
    (Formula.relation l e).bitProjection.AtomicHead ∨
      (Formula.relation l e).bitProjection=(RawBank.supportTruth n).neg := by
  by_cases hk : k=1
  · exact Or.inl (by simp [Formula.bitProjection,hk,Formula.AtomicHead])
  · exact Or.inr (by simp [Formula.bitProjection,hk])

/-- Unary projection preserves actual external subformula closure if
the logical support reused by erased atoms is already present. -/
noncomputable def SubformulaFragment.bitProjection (S : SubformulaFragment)
    (present : ∀ n, RawBank.supportTruth n∈S.formulas n) : SubformulaFragment := by
  refine ⟨fun n=>(fun p=>p.bitProjection) '' S.formulas n,
    fun n=>(S.countable n).image _,?_,?_,?_⟩
  · intro n p hp
    obtain ⟨q,hq,hEq⟩ := hp
    cases q with
    | equal a b => cases hEq
    | relation l e =>
      change (Formula.relation l e).bitProjection=p.neg at hEq
      rcases Formula.bitProjection_relation_atom_or_false l e with hh|hh
      · rw [hEq] at hh
        exact hh.elim
      · rw [hh] at hEq
        cases hEq
        exact ⟨RawBank.supportTruth n,present n,rfl⟩
    | neg q =>
      change (q.bitProjection).neg=p.neg at hEq
      cases hEq
      exact ⟨q,S.of_neg hq,rfl⟩
    | conjunction ps => cases hEq
    | existsOne q => cases hEq
  · intro n ps hp j
    obtain ⟨q,hq,hEq⟩ := hp
    cases q with
    | equal a b => cases hEq
    | relation l e =>
      change (Formula.relation l e).bitProjection=Formula.conjunction ps at hEq
      rcases Formula.bitProjection_relation_atom_or_false l e with hh|hh
      · rw [hEq] at hh
        exact hh.elim
      · rw [hh] at hEq
        cases hEq
    | neg q => cases hEq
    | conjunction qs =>
      change Formula.conjunction (fun j=>(qs j).bitProjection)=Formula.conjunction ps at hEq
      cases hEq
      exact ⟨qs j,S.of_conjunction hq j,rfl⟩
    | existsOne q => cases hEq
  · intro n p hp
    obtain ⟨q,hq,hEq⟩ := hp
    cases q with
    | equal a b => cases hEq
    | relation l e =>
      change (Formula.relation l e).bitProjection=p.existsOne at hEq
      rcases Formula.bitProjection_relation_atom_or_false l e with hh|hh
      · rw [hEq] at hh
        exact hh.elim
      · rw [hh] at hEq
        cases hEq
    | neg q => cases hEq
    | conjunction ps => cases hEq
    | existsOne q =>
      change (q.bitProjection).existsOne=p.existsOne at hEq
      cases hEq
      exact ⟨q,S.of_exists hq,rfl⟩


namespace RawBank

noncomputable def originalUnaryRecordSubformulaFragment (D : RawBank)
    (wf : WellFounded D.Depends) (hD : D.HasTrueSupport) (ns : ℕ→ℕ) : SubformulaFragment :=
  (D.originalRecordSubformulaFragment wf hD ns).bitProjection fun n => by
    rw [originalRecordSubformulaFragment_exact]
    refine ⟨0,?_⟩
    have eq := (D.formulaOfWF_codes wf n 0).read_unique (hD.codes0 n)
    change (D.formulaOfWF wf n 0).recoverPhysicalAddresses ns=supportTruth n
    exact (congrArg (Formula.recoverPhysicalAddresses ns) eq).trans rfl

theorem originalUnaryRecordSubformulaFragment_exact (D : RawBank) (wf : WellFounded D.Depends)
    (hD : D.HasTrueSupport) (ns : ℕ→ℕ) (n : ℕ) :
    (D.originalUnaryRecordSubformulaFragment wf hD ns).formulas n =
      range ((D.originalGroundFragment wf ns).unaryProjection n) := by
  have h := D.originalRecordSubformulaFragment_exact wf hD ns n
  change (fun p : Formula n=>p.bitProjection) '' (D.originalRecordSubformulaFragment wf hD ns).formulas n =
    range ((D.originalGroundFragment wf ns).unaryProjection n)
  rw [h]
  ext p
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,rfl⟩

theorem originalUnaryRecordSubformulaFragment_unary (D : RawBank) (wf : WellFounded D.Depends)
    (hD : D.HasTrueSupport) (ns : ℕ→ℕ) {n : ℕ} {p : Formula n}
    (hp : p∈(D.originalUnaryRecordSubformulaFragment wf hD ns).formulas n) : p.UnarySyntax := by
  rw [originalUnaryRecordSubformulaFragment_exact] at hp
  obtain ⟨j,rfl⟩ := hp
  exact Formula.bitProjection_unary _

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.originalUnaryRecordSubformulaFragment_exact
#print axioms InvariantsUniversality.GregoryFragment.RawBank.originalUnaryRecordSubformulaFragment_unary
