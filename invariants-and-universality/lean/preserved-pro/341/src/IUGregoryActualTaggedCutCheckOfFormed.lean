import IUGregoryActualOriginalIndexedTheoryData
import IUGregoryActualTypedTotalWidthTransport
import IUGregoryActualCanonicalFormulaRepresentatives
import IUGregoryActualOriginalDirectSetCodesSigned
import IUGregoryNativeRawPairAndRunValueStock
import IUGregoryNativeRawCollectionStock
import IUGregoryRawInternalUnionStock
import IUGregorySaturationElementaryUnion

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

namespace RawBank

/-- The selected raw tagged check has its original semantics at
these supplied physical addresses. The raw pair and root-roster
readbacks can come from a single bounded collected packet, with no
need to choose or re-encode the check a second time. -/
theorem actual_original_tagged_cut_check_of_formed
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega n J : ℕ} (B : RawBank)
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (H : OmegaStandard E nums omega)
    (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (c : {c : ℕ // RawTaggedTypeCut (rawMem E) J T.typeRoots c})
    (i : {i : ℕ // rawMem E i J}) (g m k : ℕ)
    (hg : ∀ j,rawMem E j g ↔
      ∃ row,rawMem E row c.val ∧ ModelsSetPair (rawMem E) row i.val j)
    (hm : ModelsSetPair (rawMem E) m (nums 3) g)
    (hk : ModelsSetPair (rawMem E) k (nums 2) m) :
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 k ∧
    B.UsesOnlySymbols (OriginalNumeralSymbol nums) n (k+4) ∧
    B.markedSelectedFormula wf nums n k ∈
        (originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n ∧
      ∀ (D : Type u) (I : RelationTape D) (t : Fin n→D),
        (B.markedSelectedFormula wf nums n k).realize I t ↔
        ∃ a, ∀ p ∈ B.markedSelectedFormula wf nums (n+1) ''
          {j | ∃ row,rawMem E row c.val ∧ ModelsSetPair (rawMem E) row i.val j},
          p.realize I (Fin.snoc t a) := by
  let R := rawMem E
  have memberInfo (j : ℕ) (hj : R j g) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+1) 0 j ∧
      B.UsesOnlySymbols (OriginalNumeralSymbol nums) (n+1) (j+4) := by
    obtain ⟨row,hrow,hPair⟩ := (hg j).mp hj
    obtain ⟨k,p,_hk,hp,hPair'⟩ := c.property row hrow
    obtain ⟨ik,jp⟩ := hPair.components_unique hPair'
    subst k
    subst p
    exact T.typedMarked_of_mem_typeRoots i.property hp
  have typedM : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 1 m :=
    .allNode hm (fun j hj=>(memberInfo j hj).1.as_existential_body)
  have typedK : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 k :=
    .binderNode hk typedM
  obtain ⟨mHead,mChild⟩ := (parser.2 (n+1) m).2.2.2.1 g hm
  have kHead := (parser.2 n k).2.2.1 m hk
  have mMarked : B.UsesOnlySymbols (OriginalNumeralSymbol nums) (n+1) (m+4) := by
    apply UsesOnlySymbols.of_local
    · intro a l e he
      rw [mHead] at he
      cases he
    · intro depth j hDep
      have split : ∃ r,(depth,j)=((n+1),B.conjunct (n+1) (m+4) r) := by
        simpa only [RawBank.Depends,mHead] using hDep
      obtain ⟨r,eq⟩ := split
      rw [mChild r] at eq
      by_cases h : R r g
      · rw [ite_eq_left h] at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact (memberInfo r h).2
      · rw [ite_eq_right h] at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact RawBank.support_usesOnlySymbols parser.1 (by decide : 0<4)
  have kMarked : B.UsesOnlySymbols (OriginalNumeralSymbol nums) n (k+4) := by
    apply UsesOnlySymbols.of_local
    · intro a l e he
      rw [kHead] at he
      cases he
    · intro depth j hDep
      have eq : (depth,j)=(n+1,m+4) := by
        simpa only [RawBank.Depends,kHead] using hDep
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact mMarked
  let children (j : ℕ) : Formula (n+1) :=
    if R j g then B.formulaOfWF wf (n+1) (j+4) else supportTruth (n+1)
  have codesM : B.Codes (m+4) (Formula.conjunction children) := by
    refine .conjunction mHead (fun j=>?_ )
    rw [mChild j]
    by_cases h : R j g
    · rw [ite_eq_left h]; simpa only [ite_eq_left h,children] using B.formulaOfWF_codes wf (n+1) (j+4)
    · rw [ite_eq_right h]; simpa only [ite_eq_right h,children] using parser.1.codes0 (n+1)
  have codesK : B.Codes (k+4) (Formula.existsOne (Formula.conjunction children)) :=
    .existsOne kHead codesM
  let check := B.markedSelectedFormula wf nums n k
  refine ⟨typedK,kMarked,originalMarkedSubformulaFragment_contains_selected wf parser
    H.nat_injective typedK kMarked,?_⟩
  intro D I t
  have checkEq : check =
      (Formula.existsOne (Formula.conjunction children)).recoverPhysicalAddresses nums := by
    exact congrArg (Formula.recoverPhysicalAddresses nums)
      ((B.formulaOfWF_codes wf n (k+4)).read_unique codesK)
  change check.realize I t ↔ _
  rw [checkEq]
  change (∃ a,∀ j,((children j).recoverPhysicalAddresses nums).realize I (Fin.snoc t a)) ↔ _
  apply exists_congr
  intro a
  constructor
  · rintro h p ⟨j,hj,rfl⟩
    have hG : R j g := (hg j).mpr hj
    simpa only [children,ite_eq_left hG,markedSelectedFormula] using h j
  · intro h j
    by_cases hG : R j g
    · have hp : B.markedSelectedFormula wf nums (n+1) j ∈
          B.markedSelectedFormula wf nums (n+1) ''
          {p | ∃ row,R row c.val ∧ ModelsSetPair R row i.val p} :=
        ⟨j,(hg j).mp hG,rfl⟩
      simpa only [children,ite_eq_left hG,markedSelectedFormula] using h _ hp
    · simp [children,hG,supportTruth,Formula.recoverPhysicalAddresses,Formula.realize]

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.actual_original_tagged_cut_check_of_formed
