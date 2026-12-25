import IUGregoryActualOriginalMarkedSymbolTest
import IUGregoryActualOriginalWFFormulaRead
import IUGregoryCountableElementaryHulls
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment
namespace RawBank

/-- The exact external index spine of the actual admissible fragment:
physically typed rows at their total arities, and the four purely
logical support rows used by the literal direct decoder. Malformed
decoder cells are deliberately not included. -/
def TypedFragmentRow (E : ℕ→ℕ→Bool) (ns : ℕ→ℕ)
    (atom neg binder all n i : ℕ) : Prop :=
  i<4 ∨ ∃ base d x, n=base+d ∧ i=x+4 ∧
    TypedDirectSetCode (E:=E) ns atom neg binder all base d x

theorem typedFragmentRow_depends
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all : ℕ}
    {D : RawBank} (hD : D.ValidDirectParser E ns atom neg binder all)
    {n i m j : ℕ} (hi : TypedFragmentRow E ns atom neg binder all n i)
    (h : D.Depends (m,j) (n,i)) :
    TypedFragmentRow E ns atom neg binder all m j := by
  rcases hi with hAux|⟨base,d,x,rfl,rfl,ht⟩
  · exact Or.inl (support_depends_support hD.1 hAux h)
  · cases ht with
    | atomNode ha =>
      simp [RawBank.Depends,(hD.2 _ _).1 _ _ _ ha] at h
    | @negNode d x a hp ht =>
      rw [RawBank.Depends,(hD.2 _ _).2.1 a hp] at h
      cases h
      exact Or.inr ⟨base,d,a,rfl,rfl,ht⟩
    | @binderNode d x a hp ht =>
      rw [RawBank.Depends,(hD.2 _ _).2.2.1 a hp] at h
      cases h
      exact Or.inr ⟨base,d+1,a,Nat.add_assoc base d 1,rfl,ht⟩
    | @allNode d x a hp ht =>
      obtain ⟨he,hRows⟩ := (hD.2 _ _).2.2.2.1 a hp
      rw [RawBank.Depends,he] at h
      obtain ⟨b,e⟩ := h
      rw [hRows b] at e
      by_cases hb : rawMem E b a
      · rw [ite_eq_left hb] at e
        cases e
        exact Or.inr ⟨base,d,b,rfl,rfl,ht b hb⟩
      · rw [ite_eq_right hb] at e
        cases e
        exact Or.inl (by decide)

theorem typedFragment_of_codes
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends) {n i : ℕ} {p : Formula n}
    (hc : D.Codes i p) (hi : TypedFragmentRow E ns atom neg binder all n i) :
    p∈(D.formulaOfWF wf n) '' {j | TypedFragmentRow E ns atom neg binder all n j} :=
  ⟨i,hi,(D.formulaOfWF_codes wf n i).read_unique hc⟩

/-- The actual countable, syntactically subformula-closed fragment
view of a genuinely well-founded direct parser. Arity is base+depth,
so the child of a binder uses depth+1 without inventing a new typed
row or making an invalid shift to an equal free width. -/
noncomputable def typedSubformulaFragment
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends) (hD : D.ValidDirectParser E ns atom neg binder all) :
    SubformulaFragment where
  formulas n := (D.formulaOfWF wf n) '' {j | TypedFragmentRow E ns atom neg binder all n j}
  countable n := (Set.to_countable _).image _
  of_neg := by
    intro n p hp
    obtain ⟨i,hi,ei⟩ := hp
    have hc : D.Codes i p.neg := ei ▸ D.formulaOfWF_codes wf n i
    cases hc with
    | @neg _ _ j _ he hc =>
      exact typedFragment_of_codes wf hc
        (typedFragmentRow_depends hD hi (by simp [RawBank.Depends,he]))
  of_conjunction := by
    intro n ps hp j
    obtain ⟨i,hi,ei⟩ := hp
    have hc : D.Codes i (Formula.conjunction ps) := ei ▸ D.formulaOfWF_codes wf n i
    cases hc with
    | conjunction he hc =>
      exact typedFragment_of_codes wf (hc j)
        (typedFragmentRow_depends hD hi (by
          simpa only [RawBank.Depends,he] using
            (show ∃ r,(n,D.conjunct n i j)=(n,D.conjunct n i r) from ⟨j,rfl⟩)))
  of_exists := by
    intro n p hp
    obtain ⟨i,hi,ei⟩ := hp
    have hc : D.Codes i (Formula.existsOne p) := ei ▸ D.formulaOfWF_codes wf n i
    cases hc with
    | @existsOne _ _ j _ he hc =>
      exact typedFragment_of_codes wf hc
        (typedFragmentRow_depends hD hi (by simp [RawBank.Depends,he]))

theorem typedSubformulaFragment_contains
    {E : ℕ→ℕ→Bool} {ns : ℕ→ℕ} {atom neg binder all base d root : ℕ}
    {D : RawBank} (wf : WellFounded D.Depends) (hD : D.ValidDirectParser E ns atom neg binder all)
    (ht : TypedDirectSetCode (E:=E) ns atom neg binder all base d root) :
    D.formulaOfWF wf (base+d) (root+4) ∈ (typedSubformulaFragment wf hD).formulas (base+d) :=
  ⟨root+4,Or.inr ⟨base,d,root,rfl,rfl,ht⟩,rfl⟩

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.typedFragmentRow_depends
#print axioms InvariantsUniversality.GregoryFragment.RawBank.typedSubformulaFragment
#print axioms InvariantsUniversality.GregoryFragment.RawBank.typedSubformulaFragment_contains
