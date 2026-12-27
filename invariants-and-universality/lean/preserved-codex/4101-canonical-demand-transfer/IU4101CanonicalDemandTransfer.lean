import IU4101RestrictionSemanticCongruence
import IU4101PhysicalWordSemantics
import IU4101FreshCanonicalChild

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101SuccessorRecords IU4101OrdinalRecordRoster IU4101PhysicalCandidate IU4101PhysicalPacketRoster
open IU4101RankLabelledDemands IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
open IU4101PhysicalRecordRestriction IU4101PhysicalLabelWord IU4101UpperSemanticPlacement
open IU4101RestrictionSemanticCongruence IU4101RecordPayloadIdentity IU4101PhysicalWordSemantics
open IU4101MarkerSpine IU4102.Native Classical
noncomputable section
namespace IU4101CanonicalDemandTransfer
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 100000000
set_option maxRecDepth 22000

theorem semantic_refl (P : RawPlan M) (B C E D : M.obj) (q : N M) :
    SemanticRecord P B C E D q q :=
  ⟨rfl,Iff.rfl,fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩,⟨rfl,fun _ _ => rfl⟩,rfl,
    fun _ _ => ⟨rfl,rfl,rfl,fun _ _ => rfl⟩⟩

theorem semantic_new_tests {P : RawPlan M} {B C E D : M.obj} {q p U V : N M}
    (e : SemanticRecord P B C E D q p) :
    SemanticRecord P B C E D (withTests q U) (withTests p V) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [integer_test] using e.scalar
  · simpa only [parent_test] using e.parentPresence
  · simpa only [parent_test,lifted_test,r_test,parentLabel] using e.parentFields
  · simpa only [main_test,r_test] using e.mainWord
  · simpa only [triples_test] using e.tripleLength
  · simpa only [triples_test,s_test,r_test] using e.tripleFields

theorem compiled_congr {P : RawPlan M} {T B C E D : M.obj} {q p z : N M}
    (s : sRank q = sRank p) (r : rRank q = rRank p) (par : parentPart q = parentPart p)
    (sa : active P (sRank q)) (ra : active P (rRank q))
    (sr : IU4102.succ (rank P.I (sRank q)) (rank P.I (rRank q)))
    (up : side z ≠ 0 → sRank (observed z) = rRank q ∧ active P (rRank (observed z)) ∧
      IU4102.succ (rank P.I (sRank (observed z))) (rank P.I (rRank (observed z))))
    (e : SemanticRecord P B C E D q p) :
    compileRow P T B C E D q z = compileRow P T B C E D p z := by
  unfold compileRow
  dsimp only
  by_cases low : side z = 0
  · rw [ite_eq_left low,ite_eq_left low]
    let u := hi (observed z)
    have g := restriction_congr (T:=T)
      (by simpa only [s_test] using s)
      (by simpa only [r_test] using r)
      (by simpa only [s_test] using sa)
      (by simpa only [r_test] using ra)
      (by simpa only [s_test,r_test] using sr)
      (semantic_new_tests (U:=u) (V:=u) e)
      (by simp only [read_test]; exact ⟨rfl,fun _ _ => rfl⟩)
    rw [g]
  · rw [ite_eq_right low,ite_eq_right low]
    obtain ⟨ss,rr,adj⟩ := up low
    have labs := label_readback par e
    have word := word_of_record_semantic s r sa ra (.inl sr) e
    let a := observed z
    have word' : SemanticWord P B C E D (sRank a) (physicalWord P q) (physicalWord P p) :=
      ss.symm ▸ word
    have g := restriction_congr (T:=T)
      (q:=withTests a (physicalWord P q)) (p:=withTests a (physicalWord P p)) (by simp only [s_test])
      (by simp only [r_test]) (by simpa only [s_test,a,ss] using ra)
      (by simpa only [r_test] using rr) (by simpa only [s_test,r_test] using adj)
      (semantic_new_tests (semantic_refl P B C E D a)) (by simpa only [s_test,read_test] using word')
    rw [labs,g]

/-- The actual compiled finite demand list is byte-for-byte identical
after replacing a legal successor body by its least occurrence.
This preserves separation and all lookup constraints before the
fresh scalar and the matched physical child are chosen. -/
theorem actual_canonical_template {P : RawPlan M} {T B C E D : M.obj} {q : N M}
    (sa : active P (sRank q)) (ra : active P (rRank q))
    (sr : IU4102.succ (rank P.I (sRank q)) (rank P.I (rRank q)))
    (legal : LogicalRecord P B C E D (sRank q) (rRank q) (realize P B C E D q))
    (w : N M)
    (up : ∀ j : N M, j < lo w → side (look w j) ≠ 0 →
      sRank (observed (look w j)) = rRank q ∧ active P (rRank (observed (look w j))) ∧
      IU4102.succ (rank P.I (sRank (observed (look w j)))) (rank P.I (rRank (observed (look w j))))) :
    ∃ x : N M, First P B C E D (sRank q) (rRank q) x ∧
      let p := IU4101PhysicalPacketRoster.packet (sRank q) (rRank q) (parentPart q) x
      realize P B C E D p = realize P B C E D q ∧
      physicalDemands P T B C E D p w = physicalDemands P T B C E D q w := by
  obtain ⟨x,fx,eq⟩ := first_for_record legal
  let p := IU4101PhysicalPacketRoster.packet (sRank q) (rRank q) (parentPart q) x
  have pp : parentPart q = parentPart p := by
    simp only [p,IU4101PhysicalPacketRoster.packet,parentPart,IU4101RenderedRestrictionWords.datum,hi_cp,lo_cp]
  have ls : sRank q = sRank p := (lo_cp _ _).symm
  have lr : rRank q = rRank p := by simp only [p,IU4101PhysicalPacketRoster.packet,rRank,hi_cp,lo_cp]
  have h : realize P B C E D p = realize P B C E D q := by
    unfold realize
    rw [← ls,← lr]
    simpa only [p,IU4101PhysicalPacketRoster.packet,recordPart,IU4101RenderedRestrictionWords.datum,hi_cp] using
      (show recordAt P B C E D (sRank q) (rRank q) x = recordAt P B C E D (sRank q) (rRank q) (recordPart q) from eq.symm)
  have sem := record_readback ls lr pp h.symm
  refine ⟨x,fx,h,?_⟩
  symm
  unfold physicalDemands
  apply tab_congr_inside
  · intro Γ A i di
    exact compile_row_code P T B C E (V.const D) (Num.const q) ((Num.const w).look di)
  · intro Γ A i di
    exact compile_row_code P T B C E (V.const D) (Num.const p) ((Num.const w).look di)
  · intro j hj
    exact compiled_congr ls lr pp sa ra sr (up j hj) sem

end IU4101CanonicalDemandTransfer
