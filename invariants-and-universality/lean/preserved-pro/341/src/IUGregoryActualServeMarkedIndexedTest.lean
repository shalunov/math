import IUGregoryActualNamedSchedulerBasis
import IUGregoryActualConsequenceSaturationView
import IUGregoryActualIndexedNamedTypeAttachmentLegal
import IUGregoryActualSemanticFragmentCommitmentHelpers
import IUGregoryActualCanonicalSemanticClosures

open Set Function

namespace InvariantsUniversality.GregoryFragment.NamedCommitment
open AdmissibleHenkin

/-- Serve the full literal indexed marked request. The positive
branch chooses one acceptable witness. If it cannot, bounded
collection supplies one actual reflected source cut simultaneously
for every real index, with no externally chosen source section. -/
theorem serve_actual_marked_test_at
    {D : Type} (R : RelationTape D) {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {n J : ℕ}
    (F : ActualNamedSchedulerBasis E nums) (rawWF : WellFounded (rawMem E))
    (atLabel : F.basis.atom=nums 0) (_idLabel : F.basis.eqSym=nums 0)
    (negLabel : F.basis.neg=nums 1) (binderLabel : F.basis.binder=nums 2)
    (allLabel : F.basis.all=nums 3)
    (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (sat : ∀ n J (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J),
      ∀ check : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
        (B.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective)
        n J T.typeRoots,check.Q.holds R)
    (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
      (B.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective) n J T.typeRoots)
    (A : NamedCommitment (B.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective)
      finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)))
    (j : Fin n→Fin A.width) :
    ∃ Z : NamedCommitment (B.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective)
      finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)),
      Z.Refines A ∧ Z.TestServed Q.Q (A.names ∘ j) := by
  let K := F.basis
  let H := K.standard
  let M := rawMem E
  have tags : DirectSyntaxTags M (nums 0) K.unary (nums 3) := by
    simpa only [K,atLabel,allLabel] using K.tags
  have hn : M (nums 1) K.unary := by simpa only [K,negLabel] using K.negUnary
  have hb : M (nums 2) K.unary := by simpa only [K,binderLabel] using K.binderUnary
  have hnb : nums 1≠nums 2 := by simpa only [K,negLabel,binderLabel] using K.negBinder
  obtain ⟨O⟩ := A.legal
  obtain ⟨V⟩ := actual_consequence_saturation_view H wf rawWF parser tags hn hb hnb K.extensional
    K.pair K.ins K.coll K.sep K.union R O T Q (liftWitnessSlots j) (sat A.width J)
  exact A.serve_test_at_semantic j Q.Q V.view V.holds V.types V.reflected
    (fun i a=>actual_indexed_named_type_attachment_is_legal R H wf parser tags hn hb hnb
      K.extensional rawWF K.pair K.coll K.sep K.union K.ins A T Q j i a)
    (fun a q hq=>ActualMarkedFormulaRead.actual_semantic_name_imp_in_fragment
      H wf parser tags hn hb hnb K.pair K.ins (Fin.snoc A.names a) hq)

end InvariantsUniversality.GregoryFragment.NamedCommitment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.serve_actual_marked_test_at
