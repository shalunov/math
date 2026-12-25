import IUGregoryActualMarkedFormulaRead
import IUGregoryActualTypedTotalWidthTransport
import IUGregoryActualFiniteNamedEqualityLegal

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- A genuine typed raw row and its exact direct-parser code have
the same true sign, with no requirement that a local depth split
appear in the semantic formula selected by the parser. -/
theorem TypedDirectSetCode.true_sign_of_same_code
    {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {omega atom neg binder unary all base d x : ℕ} {B : RawBank}
    (typed : TypedDirectSetCode (E:=E) nums atom neg binder all base d x)
    (parser : B.ValidDirectParser E nums atom neg binder all)
    (H : OmegaStandard E nums omega) (tags : DirectSyntaxTags (rawMem E) atom unary all)
    (hn : rawMem E neg unary) (hb : rawMem E binder unary) (hnb : neg≠binder)
    {p : Formula (base+d)} (code : B.Codes (x+4) p)
    (I : RelationTape D) (t : Fin (base+d)→D) :
    DirectSetTruth (E:=E) nums atom neg binder all base I d x t true ↔ p.realize I t := by
  obtain ⟨f,hf,signed⟩ := typed.rawCodes_signed.{u} parser
  have e := hf.read_unique code
  subst f
  constructor
  · intro yes
    by_contra no
    have falseRow := signed D I t false
      ⟨fun h=>False.elim (Bool.false_ne_true h),fun h=>(no h).elim⟩
    exact Bool.false_ne_true (yes.value_unique H tags hn hb hnb false falseRow).symm
  · intro yes
    exact signed D I t true ⟨fun _=>yes,fun _=>rfl⟩

namespace RawBank

/-- An actual unary syntax wrapper inherits the child's marked
rows, using exactly its typed direct parser edge. -/
theorem mark_actual_unary_wrapper {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank}
    {n p child : ℕ} (tag : Bool)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (located : ModelsSetPair (rawMem E) p (if tag then nums 2 else nums 1) child)
    (marked : B.UsesOnlySymbols (OriginalNumeralSymbol nums) (if tag then n+1 else n) (child+4)) :
    B.UsesOnlySymbols (OriginalNumeralSymbol nums) n (p+4) := by
  cases tag
  · have head := (parser.2 n p).2.1 child located
    apply UsesOnlySymbols.of_local
    · intro k l args he
      rw [head] at he
      cases he
    · intro m j hd
      have eq : (m,j)=(n,child+4) := by simpa only [RawBank.Depends,head] using hd
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact marked
  · have head := (parser.2 n p).2.2.1 child located
    apply UsesOnlySymbols.of_local
    · intro k l args he
      rw [head] at he
      cases he
    · intro m j hd
      have eq : (m,j)=(n+1,child+4) := by simpa only [RawBank.Depends,head] using hd
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact marked

end RawBank

namespace ActualMarkedFormulaRead

/-- A named child at total width n+1 becomes the real existential
body at depth one over n base names. Both code reads refer to the
same actual row and the same n+1-tuple, not different assignments
or a substitution of the extra coordinate. -/
theorem wrapActualExists
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ q,ModelsSetPair (rawMem E) q a b)
    {p : Formula (n+1)} (A : ActualMarkedFormulaRead.{u} (E:=E) nums B p) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B p.existsOne) := by
  obtain ⟨root,hRoot⟩ := pair (nums 2) A.root
  have typed := A.typed.as_existential_body
  have markedRoot := RawBank.mark_actual_unary_wrapper true parser hRoot A.marked
  obtain ⟨q,code,_⟩ := A.typed.rawCodes_signed.{u} parser
  refine ⟨⟨root,.binderNode hRoot typed,markedRoot,?_⟩⟩
  intro D I hEq t
  have child (s : Fin (n+1)→D) :
      DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 1 A.root s true ↔
        p.realize (originalAddressTape nums I) s :=
    (typed.true_sign_of_same_code parser H tags hn hb hnb code I s).trans
      ((A.typed.true_sign_of_same_code parser H tags hn hb hnb code I s).symm.trans (A.truth D I hEq s))
  change DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 root t true ↔
    ∃ a,p.realize (originalAddressTape nums I) (Fin.snoc t a)
  constructor
  · intro yes
    by_contra none
    have allFalse (a : D) :
        DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 1 A.root
          (Fin.snoc t a) false := by
      obtain ⟨b,hs⟩ := typed.literal_truth_value_exists parser I (Fin.snoc t a)
      cases b
      · exact hs
      · exact (none ⟨a,(child (Fin.snoc t a)).mp hs⟩).elim
    have no : DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 root t false :=
      .binderNo hRoot allFalse typed
    exact Bool.false_ne_true (yes.value_unique H tags hn hb hnb false no).symm
  · rintro ⟨a,ha⟩
    exact .binderYes hRoot ((child (Fin.snoc t a)).mpr ha)

/-- An actual negation wrapper keeps the complete marked child
and does not replace it by a classically equivalent syntax code. -/
theorem wrapActualNeg
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ q,ModelsSetPair (rawMem E) q a b)
    {p : Formula n} (A : ActualMarkedFormulaRead.{u} (E:=E) nums B p) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B p.neg) := by
  obtain ⟨root,hRoot⟩ := pair (nums 1) A.root
  have markedRoot := RawBank.mark_actual_unary_wrapper false parser hRoot A.marked
  refine ⟨⟨root,.negNode hRoot A.typed,markedRoot,?_⟩⟩
  intro D I hEq t
  change DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 root t true ↔
    ¬p.realize (originalAddressTape nums I) t
  constructor
  · intro yes positive
    have opposite : DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 root t false :=
      .negNode hRoot ((A.truth D I hEq t).mpr positive)
    exact Bool.false_ne_true (yes.value_unique H tags hn hb hnb false opposite).symm
  · intro no
    obtain ⟨b,hs⟩ := A.typed.literal_truth_value_exists parser I t
    cases b
    · exact .negNode hRoot hs
    · exact (no ((A.truth D I hEq t).mp hs)).elim

end ActualMarkedFormulaRead
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.TypedDirectSetCode.true_sign_of_same_code
#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.wrapActualExists
#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.wrapActualNeg
