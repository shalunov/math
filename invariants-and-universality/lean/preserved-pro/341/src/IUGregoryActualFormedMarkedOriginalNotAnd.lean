import IUGregoryActualTypedTotalWidthTransport
import IUGregoryActualCanonicalFormulaRepresentatives
import IUGregoryActualOriginalDirectSetCodesSigned

open Set Function
open scoped Classical
universe formedD

namespace InvariantsUniversality.GregoryFragment.RawBank

/-- The *supplied* negation address is read in the same whole canonical
roster, preserving the exact old assignment. Its body is not reconstructed. -/
theorem marked_negation_at_formed_pair
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (B : RawBank)
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {n root body : ℕ}
    (pair : ModelsSetPair (rawMem E) root (nums 1) body)
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 body)
    (mark : B.UsesOnlySymbols (OriginalNumeralSymbol nums) n (body+4)) :
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root ∧
    B.UsesOnlySymbols (OriginalNumeralSymbol nums) n (root+4) ∧
    ∀ (D : Type formedD) (I : RelationTape D) (t : Fin n→D),
      (B.markedSelectedFormula wf nums n root).realize I t ↔
        ¬(B.markedSelectedFormula wf nums n body).realize I t := by
  have head := (parser.2 n root).2.1 body pair
  refine ⟨.negNode pair typed,?_,?_⟩
  · apply UsesOnlySymbols.of_local
    · intro k symbol args e
      rw [head] at e
      cases e
    · intro m p h
      have down : (m,p)=(n,body+4) := by simpa only [RawBank.Depends,head] using h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj down
      exact mark
  · intro D I t
    have codes : B.Codes (root+4) (.neg (B.formulaOfWF wf n (body+4))) :=
      .neg head (B.formulaOfWF_codes wf n (body+4))
    have eq := (B.formulaOfWF_codes wf n (root+4)).read_unique codes
    unfold markedSelectedFormula
    rw [eq]
    rfl

/-- Read the formed physical conjunction without any extra enumeration.
The parser supplies the ordinary checked support truth at all missing
addresses. Typing and symbol proofs are a separate obligation. -/
theorem marked_conjunction_read_at_formed_pair
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (B : RawBank)
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {n root body : ℕ}
    (pair : ModelsSetPair (rawMem E) root (nums 3) body) :
    ∀ (D : Type formedD) (I : RelationTape D) (t : Fin n→D),
      (B.markedSelectedFormula wf nums n root).realize I t ↔
        ∀ p,rawMem E p body → (B.markedSelectedFormula wf nums n p).realize I t := by
  
  obtain ⟨head,kids⟩ := (parser.2 n root).2.2.2.1 body pair
  intro D I t
  let ps (i : ℕ) : Formula n := if rawMem E i body then B.formulaOfWF wf n (i+4) else supportTruth n
  have codes : B.Codes (root+4) (.conjunction ps) := by
    refine .conjunction head (fun i=>?_ )
    rw [kids i]
    by_cases hi : rawMem E i body
    · simpa only [ps,ite_eq_left hi] using B.formulaOfWF_codes wf n (i+4)
    · simpa only [ps,ite_eq_right hi] using parser.1.codes0 n
  have eq := (B.formulaOfWF_codes wf n (root+4)).read_unique codes
  unfold markedSelectedFormula
  rw [eq]
  change (∀ i,((ps i).recoverPhysicalAddresses nums).realize I t) ↔ _
  constructor
  · intro h i hi
    simpa only [ps,ite_eq_left hi] using h i
  · intro h i
    by_cases hi : rawMem E i body
    · simpa only [ps,ite_eq_left hi] using h i hi
    · simp [ps,hi,supportTruth,Formula.recoverPhysicalAddresses,Formula.realize]

/-- The formed set-conjunction reads *all* actual members of its
physical body. An unmatched external address is the checked
original support truth, not a membership or a fresh formula. -/
theorem marked_conjunction_at_formed_pair
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (B : RawBank)
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {n root body : ℕ}
    (pair : ModelsSetPair (rawMem E) root (nums 3) body)
    (members : ∀ p,rawMem E p body →
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p ∧
      B.UsesOnlySymbols (OriginalNumeralSymbol nums) n (p+4)) :
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root ∧
    B.UsesOnlySymbols (OriginalNumeralSymbol nums) n (root+4) ∧
    ∀ (D : Type formedD) (I : RelationTape D) (t : Fin n→D),
      (B.markedSelectedFormula wf nums n root).realize I t ↔
        ∀ p,rawMem E p body → (B.markedSelectedFormula wf nums n p).realize I t := by
  let R := rawMem E
  obtain ⟨head,kids⟩ := (parser.2 n root).2.2.2.1 body pair
  refine ⟨.allNode pair (fun p hp=>(members p hp).1),?_,?_⟩
  · apply UsesOnlySymbols.of_local
    · intro k symbol args e
      rw [head] at e
      cases e
    · intro m p edge
      have descend : ∃ i,(m,p)=(n,B.conjunct n (root+4) i) := by
        simpa only [RawBank.Depends,head] using edge
      obtain ⟨i,h⟩ := descend
      rw [kids i] at h
      by_cases hi : R i body
      · rw [if_pos hi] at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact (members i hi).2
      · rw [if_neg hi] at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact support_usesOnlySymbols parser.1 (by decide : 0<4)
  · exact B.marked_conjunction_read_at_formed_pair.{formedD} wf parser pair

end InvariantsUniversality.GregoryFragment.RawBank

#print axioms InvariantsUniversality.GregoryFragment.RawBank.marked_negation_at_formed_pair
#print axioms InvariantsUniversality.GregoryFragment.RawBank.marked_conjunction_at_formed_pair
