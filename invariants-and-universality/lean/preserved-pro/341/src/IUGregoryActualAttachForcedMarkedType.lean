import IUGregoryActualConsequenceSaturationView
import IUGregoryActualIndexedNamedTypeAttachmentLegal
import IUGregoryActualForcedPositiveIndexedSaturation
import IUGregoryActualSemanticFragmentCommitmentHelpers
import IUGregoryActualCanonicalSemanticClosures

open Set Function

namespace InvariantsUniversality.GregoryFragment.NamedCommitment
open AdmissibleHenkin

/-- For a forced disjunction of actual marked types, the same
native consequence test yields a positive attachment. This is
not an appeal to the negative Serve arm: its physical joint
cut test and the force already at A prove actual local existence. -/
theorem attach_forced_actual_marked_type
    {D : Type} (R : RelationTape D)
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n J : ℕ}
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b) (rawWF : WellFounded (rawMem E))
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E))
    (A : NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
      finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)))
    (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
      (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) n J T.typeRoots)
    (j : Fin n→Fin A.width)
    (sat : ∀ (K : ActualOriginalIndexedTheory (E:=E) nums B (A.width+1) J)
      (Check : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
        (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) A.width J K.typeRoots),Check.Q.holds R)
    (forced : ∀ (X : Type) (I : RelationTape X) (s : Fin A.width→X),theoryRealizes A.theory I s →
      ∃ i a,theoryRealizes (Q.Q.types i) I (Fin.snoc (s ∘ j) a)) :
    ∃ Z : NamedCommitment (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
      finitePairBaseReduct R (fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)),
      Z.Refines A ∧ ∃ i a,∀ p∈Q.Q.types i,Z.Forces p (Fin.snoc (A.names ∘ j) a) := by
  let P := RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective
  let target := fun i=>(fun q=>q.renameSlots (liftWitnessSlots j)) '' Q.Q.types i
  obtain ⟨O⟩ := A.legal
  obtain ⟨V⟩ := actual_consequence_saturation_view H wf rawWF parser tags hn hb hnb ext
    pair ins coll sep union R O T Q (liftWitnessSlots j) sat
  have cut c : ∃ check∈P.formulas A.width,∀ (X : Type) (I : RelationTape X) (s : Fin A.width→X),
      check.realize I s ↔ ∃ i a,∀ p∈V.view.slices c i,p.realize I (Fin.snoc s a) := by
    rw [V.slices]
    exact B.original_tagged_common_cut_joint_check H wf parser pair coll sep union V.indexed V.checked c
  have entails (X : Type) (I : RelationTape X) (s : Fin A.width→X) (h : theoryRealizes A.theory I s) :
      ∃ i a,theoryRealizes (target i) I (Fin.snoc s a) := by
    obtain ⟨i,a,hType⟩ := forced X I s h
    refine ⟨i,a,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    apply (p.realize_renameSlots I _ _).mpr
    rw [liftWitnessSlots_read]
    exact hType p hp
  obtain ⟨i,a,accept⟩ :=
    acceptable_witness_of_forced_indexed_test P finitePairBaseReduct R A.theory A.names
      A.acceptable V.view target V.holds V.types cut entails
  let legal := actual_indexed_named_type_attachment_is_legal R H wf parser tags hn hb hnb
    ext rawWF pair coll sep union ins A T Q j i a
  let imp := fun q hq=>ActualMarkedFormulaRead.actual_semantic_name_imp_in_fragment
    H wf parser tags hn hb hnb pair ins (Fin.snoc A.names a) (q:=q) hq
  let Z := A.attachWithSemanticImp a (target i) accept legal imp
  exact ⟨Z,A.attach_semantic_refines _ _ _ _ _,i,a,
    fun p hp=>A.attach_semantic_forces_renamed a (target i) accept legal imp j ⟨p,hp,rfl⟩⟩

end InvariantsUniversality.GregoryFragment.NamedCommitment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.attach_forced_actual_marked_type
