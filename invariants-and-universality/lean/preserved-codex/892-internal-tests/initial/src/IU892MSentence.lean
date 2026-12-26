import IU892MPrinted

/-! One closed sentence valid as a statement in every universe of models.
The two schema lemmas allow any formula parameter sort and arbitrary
assignments. No satisfaction of the small-tests sentence is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

noncomputable def printedSentence : L.Sentence :=
  Code.universal (Code.fInModel (Sum.inr ()))

theorem sentence_read (M : Type u) [L.Structure M] :
    printedSentence.Realize M ↔
      ∀ w : M, Omega w → AD w → ∀ c n P h d t, CantorSpace c w → Prefix P n c w →
        PowerOf h n c → ProductOf d h c → MapTo t d c → ManyThin P n t c w →
        (∀ mu, Probability mu c w → ∃ N, NullBorel mu N c w ∧ CoversFirst P n t N c w) ∧
        (∀ u nu, MapTo u h c → Avoids P n u c w → Probability nu c w →
          ∃ N, VerticalNull nu N c w ∧ CoversSecond P n t u N c w) := by
  unfold Sentence.Realize printedSentence
  exact (Code.universal_read _ _).trans (forall_congr' fun _ => Code.fInModel_read _ _)

theorem exact_target (M : Type u) [L.Structure M] :
    ChoosingSmallTests M ↔ (ZF M → printedSentence.Realize M) :=
  imp_congr Iff.rfl (sentence_read M).symm

theorem ZF.full_separation (Z : ZF M) (a : M) {α : Type*}
    (φ : L.Formula (α ⊕ Unit)) (v : α → M) :
    ∃ b, ∀ x, x ∈ₘ b ↔ x ∈ₘ a ∧ φ.Realize (Sum.elim v (fun _ => x)) := by
  apply Z.sep
  refine ⟨φ.relabel (Sum.map v id),fun x => Formula.realize_relabel.trans ?_⟩
  have e : plug x ∘ Sum.map v id = Sum.elim v (fun _ => x) := by
    funext i
    cases i <;> rfl
  exact iff_of_eq (congrArg (fun t => φ.Realize t) e)

theorem ZF.full_replacement (Z : ZF M) (a : M) {α : Type*}
    (φ : L.Formula ((α ⊕ Unit) ⊕ Unit)) (v : α → M)
    (h : ∀ x, x ∈ₘ a → ∃! y, φ.Realize (Sum.elim (Sum.elim v (fun _ => x)) (fun _ => y))) :
    ∃ b, ∀ y, y ∈ₘ b ↔ ∃ x, x ∈ₘ a ∧
      φ.Realize (Sum.elim (Sum.elim v (fun _ => x)) (fun _ => y)) := by
  refine Z.repl _ _ ?_ h
  refine ⟨φ.relabel (Sum.map (Sum.map v id) id),fun x y => Formula.realize_relabel.trans ?_⟩
  have e : put x y ∘ Sum.map (Sum.map v id) id =
      Sum.elim (Sum.elim v (fun _ => x)) (fun _ => y) := by
    funext i
    rcases i with (i|_)|_ <;> rfl
  exact iff_of_eq (congrArg (fun t => φ.Realize t) e)

#check printedSentence
#check sentence_read
#check exact_target
#check ZF.full_separation
#check ZF.full_replacement
#print axioms sentence_read
#print axioms exact_target
#print axioms ZF.full_separation
#print axioms ZF.full_replacement
end IU.SmallTests
