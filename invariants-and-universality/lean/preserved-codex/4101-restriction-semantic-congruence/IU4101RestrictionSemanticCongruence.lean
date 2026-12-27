import IU4101RecordPayloadIdentity
import IU4101RenderSemanticCongruence

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101OrdinalAlphabet IU4101UpperSemanticPlacement IU4101RankLabelledDemands
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101RenderSemanticCongruence
open IU4101SuccessorRecords IU4101RecordKeyFilter IU4101PhysicalKeyBorel IU4101RenderVectors
open IU4101NumericBorel IU4101ActualRankQueries IU4102.Native Classical
noncomputable section
namespace IU4101RestrictionSemanticCongruence
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 100000000
set_option maxRecDepth 22000

theorem positions_congr_inside {p q : N M → Prop} (dp : TestCode p) (dq : TestCode q)
    (n : N M) (same : ∀ j : N M, j < n → (p j ↔ q j)) :
    positions p n = positions q n := by
  let F (i : N M) := (∀ j : N M, j < i → (p j ↔ q j)) → positions p i = positions q i
  have e : IU823FO.D (base M) (fun t => F (asN M t)) := by
    let i := Num.norm (V.root M)
    apply IU823FO.D.imp
    · apply IU823FO.D.allN
      let j := Num.norm (V.last (base M))
      exact (j.lt i.up).imp ((dp j).iff (dq j))
    · exact (positions_code dp i).eq (positions_code dq i)
  apply IU823FO.D.ind (r:=F) e _ _ n same
  · intro _
    rw [pos_zero dp,pos_zero dq]
  · intro i ih h
    rw [pos_succ dp,pos_succ dq,ih (fun j hj => h j (IU823FO.trans hj (next i))),
      propext (h i (next i))]

theorem key_positions_congr {P : RawPlan M} {B C E D : M.obj} {s U U' a b : N M}
    (test : SemanticWord P B C E D s U U')
    (key : symbolAt P B C E D s a = symbolAt P B C E D s b) :
    key_positions P B C E D (cp s (cp U a)) = key_positions P B C E D (cp s (cp U' b)) := by
  unfold key_positions
  simp only [lo_cp,hi_cp]
  rw [← test.1]
  apply positions_congr_inside (eq_key_code P B C E (V.const D) (Num.const _))
    (eq_key_code P B C E (V.const D) (Num.const _))
  intro j hj
  simp only [eqKey,lo_cp,hi_cp,key,test.2 j hj]

theorem retained_congr {P : RawPlan M} {B C E D : M.obj} {q p : N M}
    (s : sRank q = sRank p)
    (rec : SemanticRecord P B C E D q p)
    (tested : SemanticWord P B C E D (sRank q) (tests q) (tests p)) :
    retainedList P B C E D q = retainedList P B C E D p := by
  unfold retainedList retained
  simp only [retainedInput,hi_cp]
  rw [← rec.tripleLength]
  apply positions_congr_inside (kept_hit_code P B C E (V.const D) (Num.const _))
    (kept_hit_code P B C E (V.const D) (Num.const _))
  intro i hi
  have rr := rec.tripleFields i hi
  simp only [keptHit,lo_cp,hi_cp,← s]
  unfold Seen
  constructor
  · rintro ⟨sa,j,hj,g⟩
    exact ⟨sa,j,tested.1 ▸ hj,by
      rw [s] at *
      exact rr.1.symm.trans (g.trans (tested.2 j hj))⟩
  · rintro ⟨sa,j,hj,g⟩
    have je : j < lo (tests q) := tested.1.symm ▸ hj
    exact ⟨sa,j,je,by
      rw [s] at *
      exact rr.1.trans (g.trans ((tested.2 j je).symm))⟩

theorem retained_bounded {P : RawPlan M} {B C E D : M.obj} {q : N M}
    {i : N M} (ii : i < lo (retainedList P B C E D q)) :
    look (retainedList P B C E D q) i < lo (triples q) := by
  let h := retainedInput q
  have eq := member_positions (kept_hit_code P B C E (V.const D) (Num.const h))
    (lo (hi (hi h))) (look (retainedList P B C E D q) i)
  have res := (eq.mp ⟨i,ii,rfl⟩).1
  simpa only [h,retainedInput,lo_cp,hi_cp] using res

open IU4101RawPayload in
theorem kept_congr {P : RawPlan M} {T B C E D : M.obj} {q p : N M}
    (s : sRank q = sRank p) (r : rRank q = rRank p)
    (sa : active P (sRank q)) (ra : active P (rRank q))
    (sr : IU4102.succ (rank P.I (sRank q)) (rank P.I (rRank q)))
    (rec : SemanticRecord P B C E D q p)
    (tested : SemanticWord P B C E D (sRank q) (tests q) (tests p)) :
    keptRows P T B C E D q = keptRows P T B C E D p := by
  have list := retained_congr s rec tested
  unfold keptRows
  simp only [hi_cp]
  rw [← list]
  apply collect_congr (render_triple_code P T B C E)
  intro i ih
  let j := look (retainedList P B C E D q) i
  have jb : j < lo (triples q) := retained_bounded ih
  obtain ⟨kk,mm,ww⟩ := rec.tripleFields j jb
  have key' : symbolAt P B C E D (sRank q) (lo (look (triples q) j)) =
      symbolAt P B C E D (sRank q) (lo (look (triples p) j)) := by
    unfold keyAt at kk
    rwa [← s] at kk
  have key := key_positions_congr tested key'
  have render := word_render_congr (T:=T) sa ra sr tested ww
  simp only [renderTriple,entryKeyInput,entryWordInput,entryOld,IU4101PhysicalRecordRestriction.original,
    putWord,lo_cp,hi_cp,← s,← r]
  change cp (key_positions P B C E D (cp (sRank q) (cp (tests q) (lo (look (triples q) j)))))
      (cp (lo (hi (look (triples q) j)))
        (wordRender P T B C E D (wire (sRank q) (rRank q) (tests q) (hi (hi (look (triples q) j)))))) =
    cp (key_positions P B C E D (cp (sRank q) (cp (tests p) (lo (look (triples p) j)))))
      (cp (lo (hi (look (triples p) j)))
        (wordRender P T B C E D (wire (sRank q) (rRank q) (tests p) (hi (hi (look (triples p) j))))))
  rw [key,mm,render]

open IU4101RawPayload in
/-- Actual full successor b|U is invariant under numeric aliases
of any semantic record or test word. The exact order, parent,
key positions, retained triples and rendered vectors all remain. -/
theorem restriction_congr {P : RawPlan M} {T B C E D : M.obj} {q p : N M}
    (s : sRank q = sRank p) (r : rRank q = rRank p)
    (sa : active P (sRank q)) (ra : active P (rRank q))
    (sr : IU4102.succ (rank P.I (sRank q)) (rank P.I (rRank q)))
    (rec : SemanticRecord P B C E D q p)
    (tested : SemanticWord P B C E D (sRank q) (tests q) (tests p)) :
    IU4101PhysicalRecordRestriction.restriction P T B C E D q =
      IU4101PhysicalRecordRestriction.restriction P T B C E D p := by
  have parent : renderParent P T B C E D q = renderParent P T B C E D p := by
    unfold renderParent
    by_cases ha : lo (parentPart q) = 0
    · rw [ite_eq_left ha,ite_eq_left (rec.parentPresence.mp ha)]
    · rw [ite_eq_right ha,ite_eq_right (fun e => ha (rec.parentPresence.mpr e))]
      obtain ⟨label,word⟩ := rec.parentFields ha
      have eq := word_render_congr (T:=T) sa ra sr tested word
      have act : wordRender P T B C E D (putWord q (liftedParent P q)) =
          wordRender P T B C E D (putWord p (liftedParent P p)) := by
        simpa only [wire,putWord,s,r] using eq
      rw [label,act]
  have hm := word_render_congr (T:=T) sa ra sr tested rec.mainWord
  have mainEq : wordRender P T B C E D (putWord q (main q)) =
      wordRender P T B C E D (putWord p (main p)) := by
    simpa only [wire,putWord,s,r] using hm
  unfold IU4101PhysicalRecordRestriction.restriction
  rw [rec.scalar,parent,mainEq,kept_congr s r sa ra sr rec tested]

end IU4101RestrictionSemanticCongruence
