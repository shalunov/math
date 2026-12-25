import IUGregoryActualAnalyticGammaRawNumericChart
import IUGregoryActualPhysicalGammaChartCompletenessCore

namespace InvariantsUniversality.GregoryFragment
open Set Function
open scoped Classical

namespace PhysicalHCReading
variable {A : Type*} {E : ℕ→ℕ→Bool} (M : PhysicalHCReading (A:=A) E)
variable (ns : ℕ→A) (hNum : ∀ n,M.val (ns n)=HCUniverse.numeral n)

include hNum in
/-- Completeness of the countable raw-graph certificate, on a
physical original root included in the actual transitive reading.
The root is preserved exactly. Every conjunction member is
matched to a named occurrence, including repeated children. -/
theorem actualGamma_complete_numeric_chart_of_physical_root
    {n : ℕ} (p : Formula n) {a : A} (h : M.val a=p.physicalSetCode) :
    ∃ chart : List ℕ→ℕ,chart []=M.raw a ∧
      ExactLiteralGammaRawAddressChart (E:=E) (M.nums ns) ⟨n,p⟩ chart ∧
      ∀ w,RawGammaNumeralAddressLocalCheck (E:=E) (M.nums ns) chart w
        (Formula.addressDigit w p) := by
  let packed : PackedLiteralGammaFormula := ⟨n,p⟩
  have hit (w : List ℕ) :
      ∃ v : A,∀ q,literalGammaAt packed w=some q→M.val v=q.2.physicalSetCode := by
    cases e : literalGammaAt packed w with
    | none =>
      refine ⟨a,fun _ bad=>?_⟩
      cases bad
    | some q =>
      obtain ⟨v,hv⟩ := M.gammaLiteralAt_exists_from_physical w h e
      refine ⟨v,fun r er=>?_⟩
      exact (Option.some.inj er) ▸ hv
  choose place chosen using hit
  let chart (w : List ℕ) := M.raw (place w)
  have valAt (w : List ℕ) (q : PackedLiteralGammaFormula)
      (hw : literalGammaAt packed w=some q) : M.val (place w)=q.2.physicalSetCode :=
    chosen w q hw
  have root : place []=a := M.val.injective ((valAt [] packed rfl).trans h.symm)
  have checked : ExactLiteralGammaRawAddressChart (E:=E) (M.nums ns) packed chart := by
    intro w k q hW
    have hv := valAt w ⟨k,q⟩ hW
    cases q with
    | equal i j =>
      exact M.physical_atom_of_eq ns hNum 0 ![i,j] hv
    | relation l e =>
      exact M.physical_atom_of_eq ns hNum (l+1) e hv
    | @neg k q =>
      have child : literalGammaAt packed (w++[0])=some ⟨k,q⟩ := by
        simpa only [literalGammaChild,ite_true] using
          literalGammaAt_snoc packed ⟨k,.neg q⟩ w 0 hW
      obtain ⟨body,hBody,hPair⟩ := M.physical_body_of_eq ns hNum 1 q.physicalSetCode hv
      have e := M.val.injective (hBody.trans (valAt (w++[0]) ⟨k,q⟩ child).symm)
      rw [e] at hPair
      exact hPair
    | @existsOne k q =>
      have child : literalGammaAt packed (w++[0])=some ⟨k+1,q⟩ := by
        simpa only [literalGammaChild,ite_true] using
          literalGammaAt_snoc packed ⟨k,.existsOne q⟩ w 0 hW
      obtain ⟨body,hBody,hPair⟩ := M.physical_body_of_eq ns hNum 2 q.physicalSetCode hv
      have e := M.val.injective (hBody.trans (valAt (w++[0]) ⟨k+1,q⟩ child).symm)
      rw [e] at hPair
      exact hPair
    | @conjunction k qs =>
      let code (i : ℕ) := (qs i).physicalSetCode
      obtain ⟨body,hBody,hPair⟩ := M.physical_body_of_eq ns hNum 3 (HCUniverse.listed code) hv
      have coincide (i : ℕ) : M.val (place (w++[i]))=code i :=
        valAt _ ⟨k,qs i⟩ (literalGammaAt_snoc packed ⟨k,.conjunction qs⟩ w i hW)
      have whole := M.physical_listed_of_eq code hBody
      refine ⟨M.raw body,hPair,?_⟩
      intro y₀
      constructor
      · intro hy
        obtain ⟨i,v,rawV,valV⟩ := whole.2 y₀ hy
        have e := M.val.injective (valV.trans (coincide i).symm)
        exact ⟨i,(congrArg M.raw e.symm).trans rawV⟩
      · rintro ⟨i,e⟩
        obtain ⟨v,valV,rawV⟩ := whole.1 i
        have same := M.val.injective (valV.trans (coincide i).symm)
        rw [same] at rawV
        rw [← e]
        exact rawV
  refine ⟨chart,congrArg M.raw root,checked,?_⟩
  intro w
  rw [Formula.addressDigit_eq_literalGammaAt]
  cases ew : literalGammaAt packed w with
  | none =>
    exact True.intro
  | some q =>
    exact (rawGammaNumeralAddressLocalCheck_exact (M.nums ns) chart w q.2).mpr
      (checked w q.2 ew)

end PhysicalHCReading
end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.PhysicalHCReading.actualGamma_complete_numeric_chart_of_physical_root
