import IU4101RecordPayloadIdentity

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101OrdinalWords IU4101SuccessorRecords IU4101PhysicalCandidate IU4101OrdinalAlphabet
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101UpperSemanticPlacement
open IU4102.Native Classical
noncomputable section
namespace IU4101RecordEqualityBack
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 60000000
set_option maxRecDepth 14000

theorem semantic_word_entry {P : RawPlan M} {B C E D : M.obj} {r a b : N M}
    (w : SemanticWord P B C E D r a b) :
    IU4101OrdinalWords.entry P B C E D r a = IU4101OrdinalWords.entry P B C E D r b := by
  obtain ⟨len,reads⟩ := w
  unfold IU4101OrdinalWords.entry
  rw [len]
  congr 1
  have f := (word_at_spec P B C E D r a).1.1
  have g := (word_at_spec P B C E D r b).1.1
  apply IU311Internal.On.ext f (len.symm ▸ g)
  intro i hi
  let k : N M := ⟨i,IU311Internal.bounded_nat (lo a) i hi⟩
  have he : read M (wordAt P B C E D r a) i = read M (wordAt P B C E D r b) i := by
    rw [(word_at_spec P B C E D r a).2 i hi,
      (word_at_spec P B C E D r b).2 i (len ▸ hi)]
    rw [show asN M i = k from asN_v k]
    exact reads k hi
  exact he

/-- The exact same semantic record cannot occupy distinct local
first-occurrence record indices beneath one fixed physical parent. -/
theorem realized_records_equal {P : RawPlan M} {B C E D : M.obj} {q p : N M}
    (r : rRank q = rRank p)
    (e : SemanticRecord P B C E D q p) :
    realize P B C E D q = realize P B C E D p := by
  have hmain := semantic_word_entry e.mainWord
  have trip : triplesAt P B C E D (sRank q) (rRank q) (triples q) =
      triplesAt P B C E D (sRank p) (rRank p) (triples p) := by
    obtain ⟨left,xread⟩ := triples_read P B C E D (sRank q) (rRank q) (triples q)
    obtain ⟨right,yread⟩ := triples_read P B C E D (sRank p) (rRank p) (triples p)
    apply IU311Internal.On.ext left (e.tripleLength.symm ▸ right)
    intro i ib
    let k : N M := ⟨i,IU311Internal.bounded_nat (lo (triples q)) i ib⟩
    obtain ⟨key,num,word⟩ := e.tripleFields k ib
    rw [xread i ib,yread i (e.tripleLength ▸ ib),show asN M i = k from asN_v k]
    rw [tripleAt,tripleAt,key,num,← r,semantic_word_entry word]
  unfold realize recordAt
  change M.ordered (integer q).v (M.ordered (IU4101OrdinalWords.entry P B C E D (rRank q) (main q))
      (M.ordered (lo (triples q)).v (triplesAt P B C E D (sRank q) (rRank q) (triples q)))) =
    M.ordered (integer p).v (M.ordered (IU4101OrdinalWords.entry P B C E D (rRank p) (main p))
      (M.ordered (lo (triples p)).v (triplesAt P B C E D (sRank p) (rRank p) (triples p))))
  rw [e.scalar,hmain,e.tripleLength,trip,r]
 
end IU4101RecordEqualityBack
