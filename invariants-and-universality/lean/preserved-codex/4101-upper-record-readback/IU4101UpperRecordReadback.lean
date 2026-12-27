import IU4101AllKeysRetained

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalKeyBorel IU4101RenderedRestrictionWords
open IU4101RecordKeyFilter IU4101SuccessorRecords IU4101PhysicalRecordRestriction IU4101AllKeysRetained Classical
noncomputable section
namespace IU4101UpperRecordReadback
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 80000000
set_option maxRecDepth 17500

def ParentAgreement (P : RawPlan M) (T B C E D : M.obj) (q p : N M) :=
  (lo (parentPart q) = 0 ↔ lo (parentPart p) = 0) ∧
  (lo (parentPart q) ≠ 0 →
    parentLabel q = parentLabel p ∧
    wordRender P T B C E D (putWord q (liftedParent P q)) =
      wordRender P T B C E D (putWord p (liftedParent P p)))

theorem parent_readback {P : RawPlan M} {T B C E D : M.obj} {q p : N M}
    (e : renderParent P T B C E D q = renderParent P T B C E D p) :
    ParentAgreement P T B C E D q p := by
  have tags := congrArg lo e
  by_cases hq : lo (parentPart q) = 0 <;> by_cases hp : lo (parentPart p) = 0
  · exact ⟨⟨fun _ => hp,fun _ => hq⟩,fun ne => (ne hq).elim⟩
  · simp only [renderParent,hq,hp,ite_true,ite_false,lo_cp] at tags
    exact ((sn (0 : N M)) tags.symm).elim
  · simp only [renderParent,hq,hp,ite_true,ite_false,lo_cp] at tags
    exact ((sn (0 : N M)) tags).elim
  · simp only [renderParent,hq,hp,ite_false] at e
    have a := congrArg (fun z => lo (hi z)) e
    have b := congrArg (fun z => hi (hi z)) e
    exact ⟨⟨fun h => (hq h).elim,fun h => (hp h).elim⟩,fun _ =>
      ⟨by simpa only [lo_cp,hi_cp] using a,by simpa only [hi_cp] using b⟩⟩

structure Agreement (P : RawPlan M) (T B C E D : M.obj) (q p : N M) : Prop where
  scalar : integer q = integer p
  parent : ParentAgreement P T B C E D q p
  mainWord : wordRender P T B C E D (putWord q (main q)) =
    wordRender P T B C E D (putWord p (main p))
  tripleLength : lo (triples q) = lo (triples p)
  tripleFields : ∀ i : N M, i < lo (triples q) →
    let a := look (triples q) i
    let b := look (triples p) i
    keyAt P B C E D (sRank q) a = keyAt P B C E D (sRank p) b ∧
    lo (hi a) = lo (hi b) ∧
    wordRender P T B C E D (putWord q (hi (hi a))) =
      wordRender P T B C E D (putWord p (hi (hi b)))

/-- Upper restriction equality really does compare every ordered field
when all old keys are included. No field can be hidden by an ordinal
rename, alias change, or deletion of an unmatched key. -/
theorem physical_upper_readback {P : RawPlan M} {T B C E D : M.obj} {q p : N M}
    (ar : active P (sRank q)) (sr : sRank q = sRank p) (tu : tests q = tests p)
    (aq : AllKeys P B C E D q) (ap : AllKeys P B C E D p)
    (same : restriction P T B C E D q = restriction P T B C E D p) :
    Agreement P T B C E D q p := by
  have ec : keptRows P T B C E D q = keptRows P T B C E D p := by
    simpa only [restriction,hi_cp] using congrArg (fun z => hi (hi (hi z))) same
  obtain ⟨lq,rq⟩ := all_key_readback ar aq
  obtain ⟨lp,rp⟩ := all_key_readback (sr ▸ ar) ap
  have l : lo (triples q) = lo (triples p) := lq.symm.trans ((congrArg lo ec).trans lp)
  refine ⟨?_,?_,?_,l,fun i ht => ?_⟩
  · simpa only [restriction,lo_cp] using congrArg lo same
  · apply parent_readback
    simpa only [restriction,hi_cp,lo_cp] using congrArg (fun z => lo (hi z)) same
  · simpa only [restriction,hi_cp,lo_cp] using congrArg (fun z => lo (hi (hi z))) same
  · let a := look (triples q) i
    let b := look (triples p) i
    have qq := rq i ht
    have pp := rp i (l ▸ ht)
    have e := congrArg (fun z => look z i) ec
    refine ⟨?_,qq.2.1.symm.trans ((congrArg (fun z => lo (hi z)) e).trans pp.2.1),
      qq.2.2.symm.trans ((congrArg (fun z => hi (hi z)) e).trans pp.2.2)⟩
    have ek := qq.1.symm.trans ((congrArg lo e).trans pp.1)
    have eq2 : key_positions P B C E D (cp (sRank q) (cp (tests q) (lo a))) =
        key_positions P B C E D (cp (sRank q) (cp (tests q) (lo b))) := by
      rw [sr,tu] at ek ⊢
      exact ek
    obtain ⟨j,hj,found⟩ := aq i ht
    have r := position_vectors_decode_key ar hj found eq2
    change symbolAt P B C E D (sRank q) (lo a) = symbolAt P B C E D (sRank p) (lo b)
    rw [←sr]
    exact r

end IU4101UpperRecordReadback
