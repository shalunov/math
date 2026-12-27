import IU4101PhysicalPacketRoster

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101OrdinalWords IU4101SuccessorRecords IU4101PhysicalCandidate
open IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101UpperSemanticPlacement IU4101PhysicalLabelWord
open IU4101RankLabelledDemands IU4102.Native Classical
noncomputable section
namespace IU4101RecordPayloadIdentity
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 70000000
set_option maxRecDepth 16000

theorem entry_word_same {P : RawPlan M} {B C E D : M.obj} {r a b : N M}
    (h : IU4101OrdinalWords.entry P B C E D r a = IU4101OrdinalWords.entry P B C E D r b) :
    SemanticWord P B C E D r a b := by
  have ab := op_inj h
  have len := N.ext ab.1
  refine ⟨len,fun i hi => ?_⟩
  have e := congrArg (fun v => read M v i.v) ab.2
  rw [(word_at_spec P B C E D r a).2 i.v (show M.mem i.v (lo a).v from hi),
    (word_at_spec P B C E D r b).2 i.v (show M.mem i.v (lo b).v from len ▸ hi),asN_v] at e
  exact e

theorem record_readback {P : RawPlan M} {B C E D : M.obj} {q p : N M}
    (s : sRank q = sRank p) (r : rRank q = rRank p) (pa : parentPart q = parentPart p)
    (e : realize P B C E D q = realize P B C E D p) :
    SemanticRecord P B C E D q p := by
  have h : recordAt P B C E D (sRank q) (rRank q) (recordPart q) =
      recordAt P B C E D (sRank q) (rRank q) (recordPart p) := by
    unfold realize at e
    rwa [← s,← r] at e
  have two := op_inj (op_inj h).2
  have three := op_inj two.2
  have len : lo (triples q) = lo (triples p) := N.ext three.1
  refine ⟨N.ext (op_inj h).1,by rw [pa],fun _ => ?_,entry_word_same two.1,len,?_⟩
  · have pL : parentLabel q = parentLabel p := congrArg (fun v => lo (hi v)) pa
    have w : liftedParent P q = liftedParent P p := by
      unfold liftedParent parentWord parentRank
      rw [pa,r]
    exact ⟨pL,by rw [w]; exact ⟨rfl,fun _ _ => rfl⟩⟩
  · intro i hi
    let v := look (triples q) i
    let w := look (triples p) i
    have eq := congrArg (fun f => read M f i.v) three.2
    change read M (triplesAt P B C E D (sRank q) (rRank q) (triples q)) i.v =
      read M (triplesAt P B C E D (sRank q) (rRank q) (triples p)) i.v at eq
    rw [(triples_read P B C E D (sRank q) (rRank q) (triples q)).2 i.v hi,
      (triples_read P B C E D (sRank q) (rRank q) (triples p)).2 i.v (len ▸ hi), asN_v] at eq
    have fst := op_inj eq
    have rest := op_inj fst.2
    exact ⟨by simpa only [← s] using fst.1,N.ext rest.1,entry_word_same rest.2⟩

/-- The actual visible integer label is insensitive to redundant
numeric aliases in the separately typed original ranked records. -/
theorem label_readback {P : RawPlan M} {B C E D : M.obj} {q p : N M}
    (pa : parentPart q = parentPart p) (e : SemanticRecord P B C E D q p) :
    physicalLabel q = physicalLabel p := by
  have hh : optionalParentLabel q = optionalParentLabel p := by
    unfold optionalParentLabel parentLabel parentWord
    rw [pa]
  have ht : tripleTail q = tripleTail p := by
    unfold tripleTail
    rw [← e.tripleLength]
    apply tab_congr_inside
    · intro Γ A a da
      exact triple_number_length_code (Num.const q) da
    · intro Γ A a da
      exact triple_number_length_code (Num.const p) da
    · intro i hi
      have tri := e.tripleFields i hi
      unfold tripleNumberLength oldTriple
      rw [tri.2.1,tri.2.2.1]
  unfold physicalLabel
  rw [e.scalar,hh,e.mainWord.1,ht]

end IU4101RecordPayloadIdentity
