import IUGregoryActualOriginalMarkedFragmentPhysicalReader
import IUGregoryActualFormedMarkedOriginalNotAnd

open Set Function
open scoped Classical
universe conjunctionD

namespace InvariantsUniversality.GregoryFragment.RawBank

/-- A negative conjunction request uses the actual child set of
the displayed original canonical formula. The external indices
are exactly the raw addresses; a missing cell is the parser's
checked true support, not a potential refutation. -/
structure ActualMarkedConjunctionChildren
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} (wf : WellFounded B.Depends)
    {n : ℕ} (ps : ℕ→Formula n) where
  members : ℕ
  typed : ∀ p,rawMem E p members→
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p ∧
      B.UsesOnlySymbols (OriginalNumeralSymbol nums) n (p+4)
  child : ∀ p,rawMem E p members→B.markedSelectedFormula wf nums n p=ps p
  absent : ∀ p,¬rawMem E p members→∀ (D : Type conjunctionD) (I : RelationTape D) (t : Fin n→D),
    (ps p).realize I t

theorem actual_marked_conjunction_children
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega n : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (ps : ℕ→Formula n)
    (member : Formula.conjunction ps ∈ (B.originalMarkedSubformulaFragment wf parser H.nat_injective).formulas n) :
    Nonempty (ActualMarkedConjunctionChildren.{conjunctionD} (E:=E) (nums:=nums) wf ps) := by
  classical
  obtain ⟨_,⟨i,⟨typed,marked⟩,rfl⟩,eq⟩ := member
  rcases typed with small|⟨base,d,root,hn,hi,typed⟩
  · have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · rw [(B.formulaOfWF_codes wf n 0).read_unique (parser.1.codes_zero n)] at eq
      simp [originalSupportOne,Formula.recoverPhysicalAddresses] at eq
    · rw [(B.formulaOfWF_codes wf n 1).read_unique (parser.1.codes_one n)] at eq
      simp [originalSupportOne,Formula.recoverPhysicalAddresses] at eq
    · rw [(B.formulaOfWF_codes wf n 2).read_unique (parser.1.codes_two n)] at eq
      cases n <;> simp [originalSupportThree,originalSupportOne,Formula.recoverPhysicalAddresses] at eq
    · rw [(B.formulaOfWF_codes wf n 3).read_unique (parser.1.codes_three n)] at eq
      cases n <;> simp [originalSupportThree,originalSupportOne,Formula.recoverPhysicalAddresses] at eq
  · subst i
    have atZero : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root :=
      typed.rebase_total_width (by simpa only [Nat.add_zero] using hn.symm)
    clear typed
    cases atZero with
    | @atomNode _ _ k l args stamp =>
      have head := (parser.2 n root).1 k l args stamp
      have code : B.Codes (root+4) (Formula.relation l args) := .relation head
      have tag := marked.root head
      rw [(B.formulaOfWF_codes wf n (root+4)).read_unique code] at eq
      change Formula.recoverPhysicalRelation nums l args=Formula.conjunction ps at eq
      rcases tag with ⟨v,rfl⟩|⟨rfl,rfl⟩
      · rw [Formula.recoverRelation_at_original_symbol nums H.nat_injective] at eq
        cases eq
      · rw [Formula.recoverRelation_at_ground_identity nums H.nat_injective] at eq
        cases eq
    | @negNode _ _ child hPair _ =>
      have head := (parser.2 n root).2.1 child hPair
      have code : B.Codes (root+4) (B.formulaOfWF wf n (child+4)).neg :=
        .neg head (B.formulaOfWF_codes wf n (child+4))
      rw [(B.formulaOfWF_codes wf n (root+4)).read_unique code] at eq
      change (B.markedSelectedFormula wf nums n child).neg=Formula.conjunction ps at eq
      cases eq
    | @binderNode _ _ child hPair _ =>
      have head := (parser.2 n root).2.2.1 child hPair
      have code : B.Codes (root+4) (B.formulaOfWF wf (n+1) (child+4)).existsOne :=
        .existsOne head (B.formulaOfWF_codes wf (n+1) (child+4))
      rw [(B.formulaOfWF_codes wf n (root+4)).read_unique code] at eq
      change (B.markedSelectedFormula wf nums (n+1) child).existsOne=Formula.conjunction ps at eq
      cases eq
    | @allNode _ _ children hPair typed =>
      let R := rawMem E
      obtain ⟨head,kids⟩ := (parser.2 n root).2.2.2.1 children hPair
      let f (k : ℕ) : Formula n := if rawMem E k children then B.formulaOfWF wf n (k+4) else supportTruth n
      have code : B.Codes (root+4) (.conjunction f) := by
        refine .conjunction head (fun k=>?_ )
        rw [kids k]
        by_cases hk : rawMem E k children
        · simpa only [f,if_pos hk] using B.formulaOfWF_codes wf n (k+4)
        · simpa only [f,if_neg hk] using parser.1.codes0 n
      rw [(B.formulaOfWF_codes wf n (root+4)).read_unique code] at eq
      change Formula.conjunction (fun k=>(f k).recoverPhysicalAddresses nums)=Formula.conjunction ps at eq
      have funEq : (fun k=>(f k).recoverPhysicalAddresses nums)=ps := Formula.conjunction.inj eq
      refine ⟨⟨children,?_,?_,?_⟩⟩
      · intro a ha
        refine ⟨typed a ha,marked.below ?_⟩
        rw [RawBank.Depends,head]
        exact ⟨a,by simp only [kids a,if_pos ha]⟩
      · intro a ha
        simpa only [markedSelectedFormula,f,if_pos ha] using congrFun funEq a
      · intro a ha D I t
        rw [← congrFun funEq a]
        simp [f,ha,supportTruth,Formula.recoverPhysicalAddresses,Formula.realize]

end InvariantsUniversality.GregoryFragment.RawBank

#print axioms InvariantsUniversality.GregoryFragment.RawBank.actual_marked_conjunction_children
