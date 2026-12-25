import IUGregoryActualMarkedUnaryWrappers

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- The exact true sign of one physical formula row, on its
unchanged base and opened slots. -/
abbrev OriginalPhysicalTrue {D : Type u} {E : ℕ→ℕ→Bool} (nums : ℕ→ℕ)
    (base : ℕ) (I : RelationTape D) (d p : ℕ) (t : Fin (base+d)→D) : Prop :=
  DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base I d p t true

namespace OriginalPhysicalTrue

variable {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary : ℕ}
variable (H : OmegaStandard E nums omega)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)

include H tags hn hb hnb in
theorem atom_exact {base d p k symbol : ℕ} {e : Fin k→Fin (base+d)}
    (stamp : TypedRawAtomTape (E:=E) nums p (nums 0) symbol e)
    (I : RelationTape D) (t : Fin (base+d)→D) :
    OriginalPhysicalTrue (E:=E) nums base I d p t ↔ I k symbol (t∘e) := by
  constructor
  · intro good
    by_contra no
    have bad : DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base I d p t false :=
      .atomNode stamp ⟨fun eq=>False.elim (Bool.false_ne_true eq),fun h=>(no h).elim⟩
    exact Bool.false_ne_true (good.value_unique H tags hn hb hnb false bad).symm
  · intro yes
    exact .atomNode stamp ⟨fun _=>yes,fun _=>rfl⟩

include H parser tags hn hb hnb in
theorem neg_exact {base d p child : ℕ}
    (shape : ModelsSetPair (rawMem E) p (nums 1) child)
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d child)
    (I : RelationTape D) (t : Fin (base+d)→D) :
    OriginalPhysicalTrue (E:=E) nums base I d p t ↔
      ¬ OriginalPhysicalTrue (E:=E) nums base I d child t := by
  constructor
  · intro good childTrue
    have bad : DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base I d p t false :=
      .negNode shape childTrue
    exact Bool.false_ne_true (good.value_unique H tags hn hb hnb false bad).symm
  · intro childNo
    obtain ⟨sign,read⟩ := typed.literal_truth_value_exists parser I t
    cases sign
    · exact .negNode shape read
    · exact (childNo read).elim

include H parser tags hn hb hnb in
theorem binder_exact {base d p child : ℕ}
    (shape : ModelsSetPair (rawMem E) p (nums 2) child)
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base (d+1) child)
    (I : RelationTape D) (t : Fin (base+d)→D) :
    OriginalPhysicalTrue (E:=E) nums base I d p t ↔
      ∃ a,OriginalPhysicalTrue (E:=E) nums base I (d+1) child (Fin.snoc t a) := by
  constructor
  · intro good
    by_contra no
    have allBad (a : D) :
        DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base I (d+1) child (Fin.snoc t a) false := by
      obtain ⟨b,read⟩ := typed.literal_truth_value_exists parser I (Fin.snoc t a)
      cases b
      · exact read
      · exact (no ⟨a,read⟩).elim
    have bad : DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base I d p t false :=
      .binderNo shape allBad typed
    exact Bool.false_ne_true (good.value_unique H tags hn hb hnb false bad).symm
  · rintro ⟨a,ha⟩
    exact .binderYes shape ha

include H parser tags hn hb hnb in
theorem conjunction_exact {base d p children : ℕ}
    (shape : ModelsSetPair (rawMem E) p (nums 3) children)
    (typed : ∀ a,rawMem E a children→
      TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base d a)
    (I : RelationTape D) (t : Fin (base+d)→D) :
    OriginalPhysicalTrue (E:=E) nums base I d p t ↔
      ∀ a,rawMem E a children→OriginalPhysicalTrue (E:=E) nums base I d a t := by
  constructor
  · intro good a ha
    obtain ⟨b,read⟩ := (typed a ha).literal_truth_value_exists parser I t
    cases b
    · have bad : DirectSetTruth (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) base I d p t false :=
        .allNo shape ha read typed
      exact (Bool.false_ne_true (good.value_unique H tags hn hb hnb false bad).symm).elim
    · exact read
  · intro allGood
    exact .allYes shape allGood

end OriginalPhysicalTrue

/-- The exact intended mark at a physical conjunction root, with
the canonical support mark at missing external reader slots.
The same proof serves each physical language transform. -/
theorem RawBank.mark_actual_conjunction_root
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {width p children : ℕ}
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (shape : ModelsSetPair (rawMem E) p (nums 3) children)
    (marks : ∀ a,rawMem E a children→
      B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) width (a+4)) :
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) width (p+4) := by
  obtain ⟨head,childIndex⟩ := (parser.2 width p).2.2.2.1 children shape
  apply RawBank.UsesOnlySymbols.of_local
  · intro k l args he
    rw [head] at he
    cases he
  · intro w slot edge
    have child : ∃ j,(w,slot)=(width,B.conjunct width (p+4) j) := by
      simpa only [RawBank.Depends,head] using edge
    obtain ⟨j,e⟩ := child
    rw [childIndex j] at e
    by_cases hj : rawMem E j children
    · rw [if_pos hj] at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact marks j hj
    · rw [if_neg hj] at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact RawBank.support_usesOnlySymbols parser.1 (by decide : 0<4)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OriginalPhysicalTrue.conjunction_exact
#print axioms InvariantsUniversality.GregoryFragment.RawBank.mark_actual_conjunction_root
