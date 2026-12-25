import IUGregoryActualAdmissibleProofSupportCheck
import IUGregoryActualOriginalIndexedTheoryData

open Set Function
universe supportD

namespace InvariantsUniversality.GregoryFragment
namespace AdmissibleHenkin

/-- Derive a true bounded support set inside the given raw admissible
structure. The support can keep surplus target-shaped evidence but
cannot contain a spurious admission or a row for a different index.
It covers the payloads of all actual target leaves in the envelope. -/
theorem actual_proof_target_support_exists
    {D : Type supportD} (R : D→D→Prop) (q : DeltaFormula 5)
    (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (union : HasInternalUnion R) (pair : ∀ a b,∃ c,ModelsSetPair R c a b)
    (param width no args index envelope : D) :
    let Q := fun p y z=>q.realize R ![param,width,p,y,z]
    ∃ used,RawProofTargetSupport R Q no args index envelope used ∧
      ∀ node j e c p,R node envelope→RawProofNode R node j e c→
        RawTargetLeafReads R Q no args e p→
        ∃ row,R row used ∧ ModelsSetPair R row index p := by
  let Q := fun p y z=>q.realize R ![param,width,p,y,z]
  obtain ⟨evidencePool,rootPool,evidenceIn,rootIn⟩ :=
    actual_proof_evidence_and_leaf_root_pools R sep union envelope
  let slots : Fin 5→D := ![param,width,no,args,envelope]
  let test : DeltaFormula 6 := DeltaFormula.rawTargetLeafEnvelopeF q 0 1 2 3 4 5
  have read (p : D) : test.realize R (Fin.snoc slots p) ↔
      ∃ node,R node envelope ∧ ∃ j e c,RawProofNode R node j e c ∧
        RawTargetLeafReads R Q no args e p := by
    exact DeltaFormula.realize_rawTargetLeafEnvelopeF R q 0 1 2 3 4 5 _
  obtain ⟨roots,rootRead⟩ := sep 5 test slots rootPool
  have readRoots (p : D) : R p roots ↔
      ∃ node,R node envelope ∧ ∃ j e c,RawProofNode R node j e c ∧
        RawTargetLeafReads R Q no args e p := by
    rw [rootRead p,read p]
    constructor
    · exact And.right
    · rintro ⟨node,hn,j,e,c,hNode,hLeaf⟩
      exact ⟨rootIn Q no args e p (evidenceIn node j e c hn hNode) hLeaf,
        node,hn,j,e,c,hNode,hLeaf⟩
  let packetTest : DeltaFormula 3 := DeltaFormula.actualPair 2 0 1
  let indexSlot : Fin 1→D := ![index]
  have readPacket (p row : D) :
      packetTest.realize R (Fin.append indexSlot ![p,row]) ↔ ModelsSetPair R row index p := by
    simp only [packetTest,DeltaFormula.realize_actualPair] <;> rfl
  have each (p : D) (_ : R p roots) :
      ∃ row,packetTest.realize R (Fin.append indexSlot ![p,row]) := by
    obtain ⟨row,h⟩ := pair index p
    exact ⟨row,(readPacket p row).mpr h⟩
  obtain ⟨used,covers,fromRoot⟩ :=
    collects_strongly_bounded_tuple_of_collection_and_separation R coll sep 1 packetTest indexSlot roots each
  refine ⟨used,?_,?_⟩
  · intro row h
    obtain ⟨p,hp,hPair⟩ := fromRoot row h
    exact ⟨p,(readPacket p row).mp hPair,(readRoots p).mp hp⟩
  · intro node j e c p hn hNode hLeaf
    have hp := (readRoots p).mpr ⟨node,hn,j,e,c,hNode,hLeaf⟩
    obtain ⟨row,hRow,hPair⟩ := covers p hp
    exact ⟨row,hRow,(readPacket p row).mp hPair⟩

theorem RawProofTargetSupport.actual_tagged_cut
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {m J : ℕ}
    (T : ActualOriginalIndexedTheory (E:=E) nums B m J) {i no args envelope used : ℕ}
    (hi : rawMem E i J)
    (h : RawProofTargetSupport (rawMem E)
      (fun p y z=>T.q.realize (rawMem E) ![i,T.typeParam,p,y,z]) no args i envelope used) :
    RawTaggedTypeCut (rawMem E) J T.typeRoots used := by
  intro row hrow
  obtain ⟨p,hPair,_,_,_,_,_,_,hLeaf⟩ := h row hrow
  obtain ⟨_,_,y,z,_,_,_,_,_,hq⟩ := hLeaf
  exact ⟨i,p,hi,⟨y,z,hq⟩,hPair⟩

end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.actual_proof_target_support_exists
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.RawProofTargetSupport.actual_tagged_cut
