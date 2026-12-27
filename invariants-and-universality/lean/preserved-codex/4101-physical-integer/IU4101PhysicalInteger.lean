import IU4101PhysicalRecordRestriction

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101TwoSortStage IU4101ActualRankQueries IU4101RawPayload IU4101NumericBorel
open IU4101FiniteRenderBorel IU4101RenderVectors IU4101PhysicalKeyBorel
open IU4101RenderedRestrictionWords IU4101RecordKeyFilter IU4101SuccessorRecords
open IU4101PhysicalRecordRestriction Classical
noncomputable section
namespace IU4101PhysicalInteger
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 60000000
set_option maxRecDepth 15000

/-- On the actual record packet and original test word, vary only its visible integer. -/
def vary (q n : N M) :=
  cp (sRank q) (cp (rRank q) (cp (tests q) (cp (parentPart q) (cp n (hi (recordPart q))))))

theorem vary_code {q n : Γ → N M} (dq : Num A q) (dn : Num A n) :
    Num A (fun x => vary (q x) (n x)) :=
  dq.lo.cp (dq.hi.lo.cp (dq.hi.hi.lo.cp (dq.hi.hi.hi.lo.cp (dn.cp dq.hi.hi.hi.hi.hi))))

@[simp] theorem sRank_vary (q n : N M) : sRank (vary q n) = sRank q := by simp only [sRank,vary,lo_cp]
@[simp] theorem rRank_vary (q n : N M) : rRank (vary q n) = rRank q := by simp only [rRank,vary,hi_cp,lo_cp]
@[simp] theorem tests_vary (q n : N M) : tests (vary q n) = tests q := by simp only [tests,vary,hi_cp,lo_cp]
@[simp] theorem parent_vary (q n : N M) : parentPart (vary q n) = parentPart q := by
  simp only [parentPart,IU4101RenderedRestrictionWords.datum,vary,hi_cp,lo_cp]
@[simp] theorem record_vary (q n : N M) : recordPart (vary q n) = cp n (hi (recordPart q)) := by
  simp only [recordPart,IU4101RenderedRestrictionWords.datum,vary,hi_cp]
@[simp] theorem integer_vary (q n : N M) : integer (vary q n) = n := by simp only [integer,record_vary,lo_cp]
@[simp] theorem main_vary (q n : N M) : main (vary q n) = main q := by simp only [main,record_vary,hi_cp]
@[simp] theorem triples_vary (q n : N M) : triples (vary q n) = triples q := by simp only [triples,record_vary,hi_cp]
@[simp] theorem putWord_vary (q n w : N M) : putWord (vary q n) w = putWord q w := by
  simp only [putWord,sRank_vary,rRank_vary,tests_vary]
@[simp] theorem lift_vary (P : RawPlan M) (q n : N M) : liftedParent P (vary q n) = liftedParent P q := by
  simp only [liftedParent,parentWord,parentRank,parent_vary,rRank_vary]

@[simp] theorem render_parent_vary (P : RawPlan M) (T B C E D : M.obj) (q n : N M) :
    renderParent P T B C E D (vary q n) = renderParent P T B C E D q := by
  simp only [renderParent,parentLabel,parent_vary,putWord_vary,lift_vary]

@[simp] theorem retained_vary (P : RawPlan M) (B C E D : M.obj) (q n : N M) :
    retainedList P B C E D (vary q n) = retainedList P B C E D q := by
  simp only [retainedList,retainedInput,sRank_vary,tests_vary,triples_vary]

theorem render_triple_vary (P : RawPlan M) (T B C E D : M.obj) (q n f j : N M) :
    renderTriple P T B C E D (cp (cp (vary q n) f) j) =
      renderTriple P T B C E D (cp (cp q f) j) := by
  simp only [renderTriple,entryKeyInput,entryWordInput,entryOld,original,lo_cp,hi_cp,sRank_vary,
    tests_vary,triples_vary,putWord_vary]

@[simp] theorem rows_vary (P : RawPlan M) (T B C E D : M.obj) (q n : N M) :
    keptRows P T B C E D (vary q n) = keptRows P T B C E D q := by
  simp only [keptRows,retained_vary,hi_cp,collect]
  apply congrArg (fun step => iter (empty M) step (lo (retainedList P B C E D q)))
  funext j w
  rw [render_triple_vary]

/-- Every emitted field of the physical b|U other than the scalar is
    literally unchanged, including parent lift and the complete triple table. -/
theorem restriction_vary (P : RawPlan M) (T B C E D : M.obj) (q n : N M) :
    restriction P T B C E D (vary q n) = cp n (hi (restriction P T B C E D q)) := by
  simp only [restriction,integer_vary,render_parent_vary,putWord_vary,main_vary,rows_vary,hi_cp]

end IU4101PhysicalInteger
