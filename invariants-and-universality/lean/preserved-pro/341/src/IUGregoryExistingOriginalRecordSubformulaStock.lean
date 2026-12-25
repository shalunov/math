import IUGregoryActualOriginalMarkedSubformulaStock
import IUGregoryActualOriginalGroundFragment

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

/-- A zero, nonbinary memory label or an unlisted label is physically
false on the canonical old tape. The decoder introduces exactly one
negation of existing logical support, never a new logical skeleton. -/
theorem Formula.recoverPhysicalRelation_atom_or_existing_false (ns : ℕ→ℕ)
    {n k : ℕ} (l : ℕ) (e : Fin k→Fin n) :
    (Formula.recoverPhysicalRelation ns l e).AtomicHead ∨
      Formula.recoverPhysicalRelation ns l e=(RawBank.supportTruth n).neg := by
  classical
  by_cases h : ∃ j, ns j=l
  · simp only [Formula.recoverPhysicalRelation,dite_eq_left h]
    cases he : h.choose with
    | zero =>
      by_cases hk : k=2
      · exact Or.inl (by simp [Formula.recoverGroundEquality,hk,Formula.AtomicHead])
      · exact Or.inr (by simp [Formula.recoverGroundEquality,hk])
    | succ j =>
      exact Or.inl (by trivial)
  · exact Or.inr (by simp [Formula.recoverPhysicalRelation,h])

theorem Formula.recoverPhysicalAddresses_support (ns : ℕ→ℕ) (n : ℕ) :
    (RawBank.supportTruth n).recoverPhysicalAddresses ns=RawBank.supportTruth n := rfl

namespace RawBank

/-- Exactly the original record enumerator's range, not a newly
chosen fragment or a subset that may forget typed formulas needed
for the proper-pair receipt. Its fixed old-tape readdressing remains
subformula-closed, including on invalid-label fallback cells. -/
noncomputable def originalRecordSubformulaFragment (D : RawBank)
    (wf : WellFounded D.Depends) (hD : D.HasTrueSupport) (ns : ℕ→ℕ) : SubformulaFragment := by
  let S := D.subformulaFragmentOn wf (fun _ _=>True) (fun _ _ _ _ _ _=>trivial)
  have present (n : ℕ) : supportTruth n ∈ S.formulas n :=
    ⟨0,trivial,(D.formulaOfWF_codes wf n 0).read_unique (hD.codes0 n)⟩
  refine ⟨fun n=>(fun p=>p.recoverPhysicalAddresses ns) '' S.formulas n,
    fun n=>(S.countable n).image _,?_,?_,?_⟩
  · intro n p hp
    obtain ⟨q,hq,hEq⟩ := hp
    cases q with
    | equal a b => cases hEq
    | relation l e =>
      change Formula.recoverPhysicalRelation ns l e=p.neg at hEq
      rcases Formula.recoverPhysicalRelation_atom_or_existing_false ns l e with hh|hh
      · rw [hEq] at hh
        exact hh.elim
      · rw [hh] at hEq
        cases hEq
        exact ⟨supportTruth n,present n,Formula.recoverPhysicalAddresses_support ns n⟩
    | neg q =>
      change (q.recoverPhysicalAddresses ns).neg=p.neg at hEq
      cases hEq
      exact ⟨q,S.of_neg hq,rfl⟩
    | conjunction ps => cases hEq
    | existsOne q => cases hEq
  · intro n ps hp j
    obtain ⟨q,hq,hEq⟩ := hp
    cases q with
    | equal a b => cases hEq
    | relation l e =>
      change Formula.recoverPhysicalRelation ns l e=Formula.conjunction ps at hEq
      rcases Formula.recoverPhysicalRelation_atom_or_existing_false ns l e with hh|hh
      · rw [hEq] at hh
        exact hh.elim
      · rw [hh] at hEq
        cases hEq
    | neg q => cases hEq
    | conjunction qs =>
      change Formula.conjunction (fun j=>(qs j).recoverPhysicalAddresses ns)=Formula.conjunction ps at hEq
      cases hEq
      exact ⟨qs j,S.of_conjunction hq j,rfl⟩
    | existsOne q => cases hEq
  · intro n p hp
    obtain ⟨q,hq,hEq⟩ := hp
    cases q with
    | equal a b => cases hEq
    | relation l e =>
      change Formula.recoverPhysicalRelation ns l e=p.existsOne at hEq
      rcases Formula.recoverPhysicalRelation_atom_or_existing_false ns l e with hh|hh
      · rw [hEq] at hh
        exact hh.elim
      · rw [hh] at hEq
        cases hEq
    | neg q => cases hEq
    | conjunction ps => cases hEq
    | existsOne q =>
      change (q.recoverPhysicalAddresses ns).existsOne=p.existsOne at hEq
      cases hEq
      exact ⟨q,S.of_exists hq,rfl⟩

theorem originalRecordSubformulaFragment_exact (D : RawBank) (wf : WellFounded D.Depends)
    (hD : D.HasTrueSupport) (ns : ℕ→ℕ) (n : ℕ) :
    (D.originalRecordSubformulaFragment wf hD ns).formulas n =
      range (D.originalGroundFragment wf ns n) := by
  ext p
  constructor
  · rintro ⟨_,⟨i,_,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,trivial,rfl⟩,rfl⟩

theorem originalMarkedSubformulaFragment_subset_originalRecord
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends) (hD : D.ValidDirectParser E ns atom neg binder all)
    (inj : Injective ns) (n : ℕ) :
    (originalMarkedSubformulaFragment wf hD inj).formulas n ⊆
      (D.originalRecordSubformulaFragment wf hD.1 ns).formulas n := by
  rw [originalRecordSubformulaFragment_exact]
  rintro _ ⟨_,⟨i,_,rfl⟩,rfl⟩
  exact ⟨i,rfl⟩

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.originalRecordSubformulaFragment_exact
#print axioms InvariantsUniversality.GregoryFragment.RawBank.originalMarkedSubformulaFragment_subset_originalRecord
