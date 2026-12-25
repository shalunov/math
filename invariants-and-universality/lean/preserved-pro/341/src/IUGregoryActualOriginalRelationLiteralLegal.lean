import IUGregoryActualRawFiniteSyntaxObjects
import IUGregoryActualSemanticReadBank
import IUGregoryActualCanonicalFormulaRepresentatives
import IUGregoryActualDirectSetTruthValueUniqueness

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- Package the actual physical atom, or its actual physical negation,
using only the original atomic read on this finite assignment. -/
theorem actual_marked_atom_optional_negation
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary n k l p : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ q,ModelsSetPair (rawMem E) q a b)
    {args : Fin k→Fin n} (stamp : TypedRawAtomTape (E:=E) nums p (nums 0) l args)
    (label : RawBank.OriginalNumeralSymbol nums k l)
    (f : Formula n)
    (atomRead : ∀ (X : Type u) (I : RelationTape X),
      (∀ v : Fin 2→X,I 2 (nums 0) v ↔ v 0=v 1) → ∀ t : Fin n→X,
        I k l (t∘args) ↔ f.realize (originalAddressTape nums I) t)
    (negative : Bool) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B (if negative then f.neg else f)) := by
  have typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p :=
    .atomNode stamp
  have mark := RawBank.mark_physical_atom parser stamp label
  have noAtom (X : Type u) (I : RelationTape X) (t : Fin n→X) (h : ¬I k l (t∘args)) :
      DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 p t false :=
    .atomNode stamp ⟨fun e=>False.elim (Bool.false_ne_true e),fun e=>(h e).elim⟩
  have positive (X : Type u) (I : RelationTape X)
      (hEq : ∀ v : Fin 2→X,I 2 (nums 0) v ↔ v 0=v 1) (t : Fin n→X) :
      DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 p t true ↔
        f.realize (originalAddressTape nums I) t := by
    constructor
    · intro yes
      apply (atomRead X I hEq t).mp
      by_contra h
      exact Bool.false_ne_true (yes.value_unique H tags hn hb hnb false (noAtom X I t h)).symm
    · intro yes
      have atom := (atomRead X I hEq t).mpr yes
      exact .atomNode stamp ⟨fun _=>atom,fun _=>rfl⟩
  cases negative
  · exact ⟨⟨p,typed,mark,positive⟩⟩
  · obtain ⟨root,hPair⟩ := pair (nums 1) p
    have head := (parser.2 n root).2.1 p hPair
    have markedRoot : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (root+4) := by
      apply RawBank.UsesOnlySymbols.of_local
      · intro arity sym args he
        rw [head] at he
        cases he
      · intro m q hDep
        have eq : (m,q)=(n,p+4) := by simpa only [RawBank.Depends,head] using hDep
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact mark
    refine ⟨⟨root,.negNode hPair typed,markedRoot,?_⟩⟩
    intro X I hEq t
    change DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 root t true ↔
      ¬f.realize (originalAddressTape nums I) t
    constructor
    · intro yes h
      have child := (positive X I hEq t).mpr h
      have other : DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 root t false :=
        .negNode hPair child
      exact Bool.false_ne_true (yes.value_unique H tags hn hb hnb false other).symm
    · intro no
      have noRead : ¬I k l (t∘args) := fun h=>no ((atomRead X I hEq t).mp h)
      exact .negNode hPair (noAtom X I t noRead)

/-- Both signs of a named original relation, at the exact displayed
arity and finite tuple, are actual singleton Legal commitments. -/
theorem actual_original_relation_literal_is_legal
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary n k : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ q,ModelsSetPair (rawMem E) q a b) (insert : HasInternalInsert (rawMem E))
    (l : ℕ) (args : Fin k→Fin n) (negative : Bool) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B n
      {if negative then (Formula.relation l args).neg else Formula.relation l args}) := by
  obtain ⟨p,stamp⟩ := H.actual_numeral_argument_atom_tape
    (atom:=nums 0) (sym:=nums (l+1)) pair insert args
  obtain ⟨read⟩ := actual_marked_atom_optional_negation H parser tags hn hb hnb pair stamp
    (Or.inl ⟨l,rfl⟩) (Formula.relation l args) (fun _ _ _ _=>Iff.rfl) negative
  exact ActualOriginalAdmittedTheory.singleton_exists H pair _ read.typed read.marked read.truth

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_marked_atom_optional_negation
#print axioms InvariantsUniversality.GregoryFragment.actual_original_relation_literal_is_legal
