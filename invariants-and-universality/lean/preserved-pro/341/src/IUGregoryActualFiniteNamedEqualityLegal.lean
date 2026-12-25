import IUGregoryActualOriginalRelationLiteralLegal
import IUGregoryActualOriginalDirectSetCodesSigned
import IUGregoryNamedEqualityStock
import Mathlib.Data.Fintype.EquivFin

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- The actual typed root has one of the two physical truth signs.
This supplies a genuine false child if a finite conjunction fails,
without assuming arbitrary signed truth on untyped code cells. -/
theorem TypedDirectSetCode.literal_truth_value_exists
    {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {B : RawBank} {atom neg binder all base d p : ℕ}
    (typed : TypedDirectSetCode (E:=E) nums atom neg binder all base d p)
    (parser : B.ValidDirectParser E nums atom neg binder all)
    (I : RelationTape D) (t : Fin (base+d)→D) :
    ∃ b,DirectSetTruth (E:=E) nums atom neg binder all base I d p t b := by
  obtain ⟨f,_,read⟩ := typed.rawCodes_signed.{u} parser
  by_cases yes : f.realize I t
  · exact ⟨true,read D I t true ⟨fun _=>yes,fun _=>rfl⟩⟩
  · exact ⟨false,read D I t false
      ⟨fun e=>False.elim (Bool.false_ne_true e),fun h=>(yes h).elim⟩⟩

/-- A finite list of actual marked reads has a real conjunction:
insert its existing raw roots into one physical set and apply the
literal conjunction constructor. Its truth uses exactly one
unchanged tuple over the original tape. -/
theorem actual_marked_finite_conjunction
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary n m : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (insert : HasInternalInsert (rawMem E))
    (f : Formula n) (children : Fin m→Formula n)
    (leaves : ∀ j,ActualMarkedFormulaRead.{u} (E:=E) nums B (children j))
    (meaning : ∀ (X : Type u) (I : RelationTape X) (t : Fin n→X),
      f.realize I t ↔ ∀ j,(children j).realize I t) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B f) := by
  let R := rawMem E
  have empty : ∀ a,¬R a (nums 0) := by
    intro a ha
    exact Bool.false_ne_true ((H.1 a).symm.trans ha)
  obtain ⟨g,hg⟩ := actual_finite_member_set R (nums 0) empty insert (fun j=>(leaves j).root)
  obtain ⟨p,hPair⟩ := pair (nums 3) g
  have childrenTyped (j : ℕ) (hj : R j g) :
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 j := by
    obtain ⟨w,rfl⟩ := (hg j).mp hj
    exact (leaves w).typed
  have typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p :=
    .allNode hPair childrenTyped
  obtain ⟨head,atChild⟩ := (parser.2 n p).2.2.2.1 g hPair
  have mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (p+4) := by
    apply RawBank.UsesOnlySymbols.of_local
    · intro k l args he
      rw [head] at he
      cases he
    · intro width row hDep
      have descends : ∃ j,(width,row)=(n,B.conjunct n (p+4) j) := by
        simpa only [RawBank.Depends,head] using hDep
      obtain ⟨j,eq⟩ := descends
      rw [atChild j] at eq
      by_cases h : R j g
      · rw [ite_eq_left h] at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨i,rfl⟩ := (hg j).mp h
        exact (leaves i).marked
      · rw [ite_eq_right h] at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact RawBank.support_usesOnlySymbols parser.1 (by decide : 0<4)
  refine ⟨⟨p,typed,mark,?_⟩⟩
  intro X I hEq t
  change _ ↔ f.realize (originalAddressTape nums I) t
  rw [meaning X (originalAddressTape nums I) t]
  constructor
  · intro yes j
    apply ((leaves j).truth X I hEq t).mp
    by_contra notChild
    obtain ⟨b,hSign⟩ := (leaves j).typed.literal_truth_value_exists parser I t
    have falseChild : DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3)
        n I 0 (leaves j).root t false := by
      cases b
      · exact hSign
      · exact (notChild hSign).elim
    have mem : R (leaves j).root g := (hg _).mpr ⟨j,rfl⟩
    have no : DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n I 0 p t false :=
      .allNo hPair mem falseChild childrenTyped
    exact Bool.false_ne_true (yes.value_unique H tags hn hb hnb false no).symm
  · intro yes
    refine .allYes hPair (fun j hj=>?_ )
    obtain ⟨w,rfl⟩ := (hg j).mp hj
    exact ((leaves w).truth X I hEq t).mpr (yes w)

/-- The exact finite equality diagram already used by the named
scheduler is physically Legal, including repetitions and width
zero. Equality uses only the true reserved binary address. -/
theorem actual_name_equality_diagram_read
    {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary n : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (insert : HasInternalInsert (rawMem E)) (t : Fin n→D) :
    Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B (Formula.nameEqualityDiagram t)) := by
  classical
  let positions := Fin n × Fin n
  let idx := Fintype.equivFin positions
  let leaf (j : Fin (Fintype.card positions)) : Formula n :=
    let a := (idx.symm j).1
    let b := (idx.symm j).2
    if t a=t b then .equal a b else (Formula.equal a b).neg
  have each (j : Fin (Fintype.card positions)) :
      Nonempty (ActualMarkedFormulaRead.{u} (E:=E) nums B (leaf j)) := by
    let a := (idx.symm j).1
    let b := (idx.symm j).2
    let args : Fin 2→Fin n := ![a,b]
    obtain ⟨p,stamp⟩ := H.actual_numeral_argument_atom_tape
      (atom:=nums 0) (sym:=nums 0) pair insert args
    have identityRead (X : Type u) (I : RelationTape X)
        (hEq : ∀ v : Fin 2→X,I 2 (nums 0) v ↔ v 0=v 1) (s : Fin n→X) :
        I 2 (nums 0) (s∘args) ↔
          (Formula.equal a b).realize (originalAddressTape nums I) s := by
      simpa [Formula.realize,args,Function.comp_apply] using hEq (s∘args)
    have tag : RawBank.OriginalNumeralSymbol nums 2 (nums 0) := Or.inr ⟨rfl,rfl⟩
    by_cases h : t a=t b
    · have rd := actual_marked_atom_optional_negation H parser tags hn hb hnb pair stamp
        tag (Formula.equal a b) identityRead false
      simpa [leaf,a,b,h] using rd
    · have rd := actual_marked_atom_optional_negation H parser tags hn hb hnb pair stamp
        tag (Formula.equal a b) identityRead true
      simpa [leaf,a,b,h] using rd
  have meaning (X : Type u) (I : RelationTape X) (s : Fin n→X) :
      (Formula.nameEqualityDiagram t).realize I s ↔ ∀ j,(leaf j).realize I s := by
    rw [Formula.realize_nameEqualityDiagram]
    constructor
    · intro h j
      let a := (idx.symm j).1
      let b := (idx.symm j).2
      by_cases eq : t a=t b
      · simpa [leaf,a,b,eq,Formula.realize] using (h a b).mpr eq
      · simpa [leaf,a,b,eq,Formula.realize] using (fun e=>eq ((h a b).mp e) : s a≠s b)
    · intro h a b
      have value := h (idx (a,b))
      by_cases eq : t a=t b
      · have e : s a=s b := by
          simpa [leaf,eq,Formula.realize] using value
        exact ⟨fun _=>eq,fun _=>e⟩
      · have e : s a≠s b := by
          simpa [leaf,eq,Formula.realize] using value
        exact ⟨fun z=>(e z).elim,fun z=>(eq z).elim⟩
  exact actual_marked_finite_conjunction H parser tags hn hb hnb
    pair insert (Formula.nameEqualityDiagram t) leaf (fun j=>Classical.choice (each j)) meaning

theorem actual_name_equality_diagram_is_legal
    {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary n : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (insert : HasInternalInsert (rawMem E)) (t : Fin n→D) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B n {Formula.nameEqualityDiagram t}) := by
  obtain ⟨read⟩ := actual_name_equality_diagram_read H parser tags hn hb hnb pair insert t
  exact ActualOriginalAdmittedTheory.singleton_exists H pair _ read.typed read.marked read.truth

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_marked_finite_conjunction
#print axioms InvariantsUniversality.GregoryFragment.actual_name_equality_diagram_is_legal
