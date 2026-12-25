import IUGregoryActualTypedSubformulaElementaryStock
import IUGregoryActualOriginalMarkedSymbolTest

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment
namespace RawBank

/-- A literal set of rows that is closed down its actual raw
dependencies gives a real countable subformula fragment. -/
noncomputable def subformulaFragmentOn (D : RawBank) (wf : WellFounded D.Depends)
    (rows : ℕ→ℕ→Prop)
    (closed : ∀ n i m j,rows n i → D.Depends (m,j) (n,i) → rows m j) :
    SubformulaFragment where
  formulas n := (D.formulaOfWF wf n) '' {i | rows n i}
  countable n := (Set.to_countable _).image _
  of_neg := by
    intro n p hp
    obtain ⟨i,hi,ei⟩ := hp
    have hc : D.Codes i p.neg := ei ▸ D.formulaOfWF_codes wf n i
    cases hc with
    | @neg _ _ j _ he hc =>
      exact ⟨j,closed n i n j hi (by simp [RawBank.Depends,he]),
        (D.formulaOfWF_codes wf n j).read_unique hc⟩
  of_conjunction := by
    intro n ps hp j
    obtain ⟨i,hi,ei⟩ := hp
    have hc : D.Codes i (Formula.conjunction ps) := ei ▸ D.formulaOfWF_codes wf n i
    cases hc with
    | conjunction he hc =>
      refine ⟨D.conjunct n i j,closed _ _ _ _ hi ?_,
        (D.formulaOfWF_codes wf n (D.conjunct n i j)).read_unique (hc j)⟩
      simpa only [RawBank.Depends,he] using
        (show ∃ k,(n,D.conjunct n i j)=(n,D.conjunct n i k) from ⟨j,rfl⟩)
  of_exists := by
    intro n p hp
    obtain ⟨i,hi,ei⟩ := hp
    have hc : D.Codes i (Formula.existsOne p) := ei ▸ D.formulaOfWF_codes wf n i
    cases hc with
    | @existsOne _ _ j _ he hc =>
      exact ⟨j,closed n i (n+1) j hi (by simp [RawBank.Depends,he]),
        (D.formulaOfWF_codes wf (n+1) j).read_unique hc⟩

noncomputable def markedTypedSubformulaFragment
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends) (hD : D.ValidDirectParser E ns atom neg binder all)
    (allowed : ℕ→ℕ→Prop) : SubformulaFragment :=
  D.subformulaFragmentOn wf
    (fun n i=>TypedFragmentRow E ns atom neg binder all n i ∧ D.UsesOnlySymbols allowed n i)
    (fun _ _ _ _ h dep=>⟨typedFragmentRow_depends hD h.1 dep,h.2.below dep⟩)

theorem markedTypedSubformulaFragment_subset
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends) (hD : D.ValidDirectParser E ns atom neg binder all)
    (allowed : ℕ→ℕ→Prop) (n : ℕ) :
    (markedTypedSubformulaFragment wf hD allowed).formulas n ⊆ (typedSubformulaFragment wf hD).formulas n := by
  rintro p ⟨i,hi,ei⟩
  exact ⟨i,hi.1,ei⟩

theorem markedTypedSubformulaFragment_contains
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all base d root : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends) (hD : D.ValidDirectParser E ns atom neg binder all)
    (allowed : ℕ→ℕ→Prop)
    (ht : TypedDirectSetCode (E:=E) ns atom neg binder all base d root)
    (hMark : D.UsesOnlySymbols allowed (base+d) (root+4)) :
    D.formulaOfWF wf (base+d) (root+4)∈(markedTypedSubformulaFragment wf hD allowed).formulas (base+d) :=
  ⟨root+4,⟨Or.inr ⟨base,d,root,rfl,rfl,ht⟩,hMark⟩,rfl⟩

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.support_usesOnlySymbols
#print axioms InvariantsUniversality.GregoryFragment.RawBank.markedTypedSubformulaFragment
#print axioms InvariantsUniversality.GregoryFragment.RawBank.markedTypedSubformulaFragment_contains
