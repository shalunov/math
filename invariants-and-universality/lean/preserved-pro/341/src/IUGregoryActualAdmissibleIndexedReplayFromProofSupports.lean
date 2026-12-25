import IUGregoryActualAdmissibleCommonSupportUnion
import IUGregoryActualTaggedCanonicalMarkedSuite
import IUGregoryAdmissibleIndexedCommitment

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
namespace RawBank

/-- No choice of an enumeration is used here: physical inclusion of
tagged packets gives inclusion of their actual formula slices. -/
theorem OriginalTaggedTestRead.slice_subset_of_raw_subset
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {P : SubformulaFragment}
    {wf : WellFounded B.Depends} {n J : ℕ} {types : ℕ→Set ℕ}
    (Q : OriginalTaggedTestRead (E:=E) B wf nums P n J types)
    (c d : {v : ℕ // RawTaggedTypeCut (rawMem E) J types v})
    (h : ∀ x,rawMem E x c.val → rawMem E x d.val)
    (i : {v : ℕ // rawMem E v J}) :
    Q.Q.slices c i ⊆ Q.Q.slices d i := by
  rw [Q.slices_exact c i,Q.slices_exact d i]
  rintro p ⟨r,⟨row,hRow,hr⟩,rfl⟩
  exact ⟨r,⟨row,h row hRow,hr⟩,rfl⟩

/-- Exact receiver for the *negative* indexed scheduling cut. A bounded
accepted proof packet has one tagged set of source rows. Its semantic
replay may use only that set and the current stage theory. From coverage
of the actual selected consequence cut, collection supplies one physical
source cut for all indices and all rows at once.

The bounded acceptance and replay of the actual proof grammar are
upstream obligations. In particular this is not a construction of
a represented family of consequences from semantic entailment. -/
theorem original_indexed_reflection_of_bounded_proof_supports
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {P : SubformulaFragment}
    {wf : WellFounded B.Depends} {n m J : ℕ} {cons target : ℕ→Set ℕ}
    (T : OriginalTaggedTestRead.{0} (E:=E) B wf nums P m J target)
    (lift : Fin (m+1)→Fin (n+1))
    (c : {v : ℕ // RawTaggedTypeCut (rawMem E) J cons v})
    (Γ : Set (Formula n)) (red : TapeReduct.{0})
    (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (k : ℕ) (q : DeltaFormula (k+2)) (params : Fin k→ℕ)
    (coverage : ∀ x,rawMem E x c.val →
      ∃ evidence,q.realize (rawMem E) (Fin.append params ![x,evidence]))
    (unpack : ∀ x evidence,q.realize (rawMem E) (Fin.append params ![x,evidence]) →
      ∃ used proof,ModelsSetPair (rawMem E) evidence used proof)
    (tagged : ∀ x evidence used proof,rawMem E x c.val →
      q.realize (rawMem E) (Fin.append params ![x,evidence]) →
      ModelsSetPair (rawMem E) evidence used proof →
      RawTaggedTypeCut (rawMem E) J target used)
    (replay : ∀ (i : {v : ℕ // rawMem E v J}) p row evidence used proof,
      rawMem E row c.val → ModelsSetPair (rawMem E) row i.val p →
      q.realize (rawMem E) (Fin.append params ![row,evidence]) →
      ModelsSetPair (rawMem E) evidence used proof →
      ∀ legal : RawTaggedTypeCut (rawMem E) J target used,
      BaseConsequence red (theoryWithFreshType Γ ((fun f=>f.renameSlots lift) '' T.Q.slices ⟨used,legal⟩ i))
        (B.markedSelectedFormula wf nums (n+1) p)) :
    ∃ d : {v : ℕ // RawTaggedTypeCut (rawMem E) J target v},
      ∀ (i : {v : ℕ // rawMem E v J}) p row,
        rawMem E row c.val → ModelsSetPair (rawMem E) row i.val p →
        BaseConsequence red (theoryWithFreshType Γ ((fun f=>f.renameSlots lift) '' T.Q.slices d i))
          (B.markedSelectedFormula wf nums (n+1) p) := by
  let R := rawMem E
  obtain ⟨common,legalCommon,covers⟩ :=
    actual_bounded_pair_packet_tagged_support_union R coll sep union k q params
      c.val J target coverage unpack tagged
  refine ⟨⟨common,legalCommon⟩,?_⟩
  intro i p row hr hRow
  obtain ⟨evidence,used,proof,hCheck,hPair,hSub⟩ := covers row hr
  have legalUsed := tagged row evidence used proof hr hCheck hPair
  have sub := T.slice_subset_of_raw_subset ⟨used,legalUsed⟩ ⟨common,legalCommon⟩ hSub i
  have read := replay i p row evidence used proof hr hRow hCheck hPair legalUsed
  intro D I t hI
  apply read D I t
  intro x hx
  rcases hx with hTarget|hStage
  · exact hI x (Or.inl (Set.image_mono sub hTarget))
  · exact hI x (Or.inr hStage)

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.OriginalTaggedTestRead.slice_subset_of_raw_subset
#print axioms InvariantsUniversality.GregoryFragment.RawBank.original_indexed_reflection_of_bounded_proof_supports
