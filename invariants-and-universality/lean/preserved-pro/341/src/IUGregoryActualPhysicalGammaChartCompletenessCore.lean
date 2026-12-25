import IUGregoryActualLiteralGammaLocalGrammar
import IUGregoryActualPhysicalHCOriginalNodeReads
import IUGregoryActualLiteralFormulaPhysicalCode

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

namespace PhysicalHCReading
variable {A : Type*} {E : ℕ→ℕ→Bool} (M : PhysicalHCReading (A:=A) E)

/-- Physical transitivity carries each real child of an actual
source formula into the same raw presentation, not a freshly
chosen structure. -/
theorem gammaLiteralChild_exists_from_physical
    {p q : PackedLiteralGammaFormula} {a : A} (h : M.val a=p.2.physicalSetCode)
    {i : ℕ} (hc : literalGammaChild p i=some q) :
    ∃ v : A,M.val v=q.2.physicalSetCode := by
  rcases p with ⟨n,p⟩
  cases p with
  | equal x y => cases hc
  | relation l args => cases hc
  | @neg n p =>
    by_cases zi : i=0
    · have qe : (⟨n,p⟩ : PackedLiteralGammaFormula)=q :=
        Option.some.inj (by simpa only [literalGammaChild,ite_eq_left zi] using hc)
      subst q
      obtain ⟨_tag,body,_e₀,e₁,_pair⟩ := M.decoded_pair_fields
        (show M.val a=HCUniverse.orderedPair (HCUniverse.numeral 1) p.physicalSetCode from h)
      exact ⟨body,e₁⟩
    · have no : (none : Option PackedLiteralGammaFormula)=some q := by
        simpa only [literalGammaChild,ite_eq_right zi] using hc
      cases no
  | @existsOne n p =>
    by_cases zi : i=0
    · have qe : (⟨n+1,p⟩ : PackedLiteralGammaFormula)=q :=
        Option.some.inj (by simpa only [literalGammaChild,ite_eq_left zi] using hc)
      subst q
      obtain ⟨_tag,body,_e₀,e₁,_pair⟩ := M.decoded_pair_fields
        (show M.val a=HCUniverse.orderedPair (HCUniverse.numeral 2) p.physicalSetCode from h)
      exact ⟨body,e₁⟩
    · have no : (none : Option PackedLiteralGammaFormula)=some q := by
        simpa only [literalGammaChild,ite_eq_right zi] using hc
      cases no
  | @conjunction n p =>
    have qe : (⟨n,p i⟩ : PackedLiteralGammaFormula)=q := Option.some.inj hc
    subst q
    let codes (j : ℕ) := (p j).physicalSetCode
    obtain ⟨_tag,c,_tagEq,hc,_pair⟩ := M.decoded_pair_fields
      (show M.val a=HCUniverse.orderedPair (HCUniverse.numeral 3) (HCUniverse.listed codes) from h)
    obtain ⟨v,hv,_⟩ := (M.physical_listed_of_eq codes hc).1 i
    exact ⟨v,hv⟩

theorem gammaLiteralAt_exists_from_physical
    (w : List ℕ) {p q : PackedLiteralGammaFormula} {a : A}
    (h : M.val a=p.2.physicalSetCode) (atNode : literalGammaAt p w=some q) :
    ∃ v : A,M.val v=q.2.physicalSetCode := by
  induction w generalizing p q a with
  | nil =>
    have e : p=q := Option.some.inj atNode
    exact ⟨a,e ▸ h⟩
  | cons i w ih =>
    cases e : literalGammaChild p i with
    | none =>
      have no : (none : Option PackedLiteralGammaFormula)=some q := by
        simpa only [literalGammaAt,e,Option.bind] using atNode
      cases no
    | some q₀ =>
      obtain ⟨b,hb⟩ := M.gammaLiteralChild_exists_from_physical h e
      exact ih hb (by simpa only [literalGammaAt,e,Option.bind] using atNode)

end PhysicalHCReading
end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.PhysicalHCReading.gammaLiteralAt_exists_from_physical
