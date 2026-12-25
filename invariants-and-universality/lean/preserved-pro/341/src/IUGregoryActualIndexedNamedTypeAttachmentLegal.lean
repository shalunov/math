import IUGregoryActualIndexedLiteralSectionLegal
import IUGregoryActualTaggedCanonicalMarkedSuite
import IUGregoryActualFreshTheoryLegalTransport
import IUGregoryActualFiniteNamedEqualityLegal
import IUGregoryNamedServeStock

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.NamedCommitment

/-- The positive scheduler stage is actually Legal. The old theory is
transported along the fresh-prefix embedding, the *selected* indexed
type along the exact lifted requested slots, and the actual old
carrier name contributes its whole equality diagram. All three pieces
are joined by the real bounded union of their programs. -/
theorem actual_indexed_named_type_attachment_is_legal
    {D : Type} (R : RelationTape D)
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n J : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a ↔ rawMem E z b)→a=b)
    (rawWF : WellFounded (rawMem E))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E))
    (A : NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
      finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)))
    (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
      (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) n J T.typeRoots)
    (j : Fin n→Fin A.width) (i : {v : ℕ // rawMem E v J}) (a : D) :
    Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a))
        (theoryWithFreshType A.theory ((fun q=>q.renameSlots (liftWitnessSlots j)) '' Q.Q.types i)))) := by
  obtain ⟨base⟩ := A.legal
  obtain ⟨old⟩ := base.fresh_lift_exists parser H tags hn hb hnb ext rawWF pair coll sep union ins
  have indexed : Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B (n+1) (Q.Q.types i)) := by
    rw [Q.types_exact i]
    exact T.actual_fixed_index_section_legal i wf parser H tags hn hb hnb pair
  obtain ⟨typed⟩ := indexed
  obtain ⟨moved⟩ := typed.actual_named_rename_legal parser H tags hn hb hnb ext rawWF pair coll sep union ins
    (liftWitnessSlots j)
  have withType : Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B (A.width+1)
      (theoryWithFreshType A.theory ((fun q=>q.renameSlots (liftWitnessSlots j)) '' Q.Q.types i))) := by
    simpa only [theoryWithFreshType,Set.empty_union] using moved.union_exists old pair
  obtain ⟨carried⟩ := withType
  obtain ⟨eq⟩ := actual_name_equality_diagram_is_legal H parser tags hn hb hnb pair ins (Fin.snoc A.names a)
  simpa using eq.union_exists carried pair

end InvariantsUniversality.GregoryFragment.NamedCommitment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.actual_indexed_named_type_attachment_is_legal
