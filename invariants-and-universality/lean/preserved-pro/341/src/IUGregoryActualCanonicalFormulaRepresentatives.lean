import IUGregoryActualOriginalMarkedSubformulaStock
import IUGregoryActualMarkedFormulaRead

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
namespace RawBank

/-- Select the exact original reading of the given typed physical
address. The four support rows are not fresh formula addresses. -/
noncomputable def markedSelectedFormula (D : RawBank) (wf : WellFounded D.Depends)
    (nums : ℕ→ℕ) (n p : ℕ) : Formula n :=
  (D.formulaOfWF wf n (p+4)).recoverPhysicalAddresses nums

theorem originalMarkedSubformulaFragment_contains_selected
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {atom neg binder all base d p : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends)
    (parser : D.ValidDirectParser E nums atom neg binder all) (inj : Injective nums)
    (typed : TypedDirectSetCode (E:=E) nums atom neg binder all base d p)
    (marked : D.UsesOnlySymbols (OriginalNumeralSymbol nums) (base+d) (p+4)) :
    D.markedSelectedFormula wf nums (base+d) p ∈
      (originalMarkedSubformulaFragment wf parser inj).formulas (base+d) :=
  ⟨D.formulaOfWF wf (base+d) (p+4),
    markedTypedSubformulaFragment_contains wf parser (OriginalNumeralSymbol nums) typed marked,
    rfl⟩

/-- An actual marked physical atom has no lower dependency edges.
All retained meaning comes from its actual typed frame and label. -/
theorem mark_physical_atom
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {atom neg binder all n k p l : ℕ}
    {D : RawBank} (parser : D.ValidDirectParser E nums atom neg binder all)
    {args : Fin k→Fin n} (stamp : TypedRawAtomTape (E:=E) nums p atom l args)
    (label : OriginalNumeralSymbol nums k l) :
    D.UsesOnlySymbols (OriginalNumeralSymbol nums) n (p+4) := by
  have atRoot := (parser.2 n p).1 k l args stamp
  apply UsesOnlySymbols.of_local
  · intro k' l' args' e
    rw [atRoot] at e
    cases e
    exact label
  · intro m j edge
    exact False.elim (by simpa [RawBank.Depends,atRoot] using edge)

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.originalMarkedSubformulaFragment_contains_selected
#print axioms InvariantsUniversality.GregoryFragment.RawBank.mark_physical_atom
