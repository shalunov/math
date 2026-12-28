import IU4102NewClassLookup
import IU4102ProjectOther

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 86000000
set_option maxRecDepth 22000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i j c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z : N M}

open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage

open IU4101RankLabelledDemands IU4101PhysicalInteger IU4101PhysicalWordSemantics
open IU4101RecordPayloadIdentity IU4101CanonicalDemandTransfer IU4101UpperSemanticPlacement
open IU4101CanonicalRawPoint IU4101OrderedNumericWords IU4101PhysicalMainWindow
open IU4101MixedPhysicalPlacement IU4101ActualMixedChild IU4101LookupBank IU4101MarkerOwnership
variable {K : M.obj} {low up downBits upBits part bound W : N M}

/-- Compare only the retained rows, independently of the main word. -/
structure RowsMatch (s : Setting M) (H d t : M.obj) (u z a b : N M) : Prop where
  count : lo (keptAt s H d u a) = lo (keptAt s H t u b)
  rows : ∀ j, j < lo (keptAt s H d u a) →
    TripleMatch s H d t u z a b (look (keptAt s H d u a) j) (look (keptAt s H t u b) j)

section
variable {s} {v : N M}

theorem RowsMatch.symm (q : RowsMatch s H d t u z a b) : RowsMatch s H t d u z b a := by
  refine ⟨q.count.symm,fun j hj => ?_⟩
  have e := q.rows j (q.count.symm ▸ hj)
  exact ⟨e.1.symm,e.2.1.symm,e.2.2.reverse⟩

theorem RowsMatch.trans (q : RowsMatch s H d t u z a b) (r : RowsMatch s H t x u z b v) :
    RowsMatch s H d x u z a v := by
  refine ⟨q.count.trans r.count,fun j hj => ?_⟩
  have e := q.rows j hj
  have f := r.rows j (q.count ▸ hj)
  exact ⟨e.1.trans f.1,e.2.1.trans f.2.1,e.2.2.chain f.2.2⟩

theorem WordMatch.truncate (q : WordMatch s H d t u z (append a v) b) :
    ∃ w, WordMatch s H d t u z a w := by
  have test : Inside (look b) := graph_exists ((Num.const b).look (Num.norm (V.root M)))
  refine ⟨tab (lo a) (look b),(lo_tab _ _).symm,fun j hj => ?_⟩
  have e := q.2 j (tll hj (append_left a v).1)
  rw [(append_left a v).2 _ hj] at e
  rw [look_tab test hj]
  exact e

end

theorem recode_rows (hd : M.mem d s.P.X) (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (sub : M.sub H (alphabet (bookOf s h) d k)) {scalar word : N M}
    (eq : realize s.P s.B s.C s.E d (full s d i n) =
      recordAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i)
        (cp scalar (cp word (triples (full s d i m))))) :
    integer (full s d i n) = scalar ∧
      WordMatch s H d d (rankIndex s.P k) (rankIndex s.P i) (main (full s d i n)) word ∧
      RowsMatch s H d d (rankIndex s.P k) (rankIndex s.P i) (full s d i n) (full s d i m) := by
  let u := rankIndex s.P k
  let a := full s d i n
  let b := full s d i m
  obtain ⟨sc,mainE,len,atJ⟩ := realize_code_fields s (full_ranks s ia pr d n) eq
  have ln : lo (triples a) = lo (triples b) := len
  have same : keptAt s H d u a = keptAt s H d u b := by
    unfold keptAt
    rw [ln]
    apply positions_congr_inside (kept_by_code s H d u a) (kept_by_code s H d u b)
    intro j hj
    have e := (atJ j (ln.symm ▸ hj)).1
    exact iff_of_eq (congrArg (fun v => M.mem v H) e)
  refine ⟨sc,match_self s (adj_self s hd ia pr) sub mainE,congrArg lo same,?_⟩
  intro j hj
  change TripleMatch s H d d u _ a b (look (keptAt s H d u a) j) (look (keptAt s H d u b) j)
  rw [← same]
  have e := atJ _ (kept_old s H d u a hj).1
  exact ⟨e.1,e.2.1,match_self s (adj_self s hd ia pr) sub e.2.2⟩

/-- A partner after extending the main word would already give a partner
for its original prefix and the original scalar and parent. -/
theorem local_persists (act : Actual s h D₀) (e : Earlier s h d t k)
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (alone : ¬ ∃ l, Restricted s (shared (bookOf s h) d t k) d t k i m l)
    {y T : N M}
    (eq : realize s.P s.B s.C s.E d (full s d i n) =
      recordAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i)
        (cp y (cp (append (main (full s d i m)) T) (triples (full s d i m))))) :
    ¬ ∃ l, Restricted s (shared (bookOf s h) d t k) d t k i n l := by
  rintro ⟨l,nl⟩
  let a := full s d i m
  let b := full s t i l
  let H := shared (bookOf s h) d t k
  have left := shared_left (bookOf s h) d t k
  have right := shared_right (bookOf s h) d t k
  obtain ⟨_,word,rows⟩ := recode_rows s h e.left ia pr left eq
  have fields := (restriction_iff_fields s h ia pr left right).mp nl
  have between : RowsMatch s H d t (rankIndex s.P k) (rankIndex s.P i)
      (full s d i n) b := ⟨fields.count,fields.rows⟩
  obtain ⟨w,tr⟩ := (word.reverse.chain fields.mainWord).truncate
  let code := cp (integer a) (cp w (triples b))
  have leg : LogicalRecord s.P s.B s.C s.E t (rankIndex s.P k) (rankIndex s.P i)
      (recordAt s.P s.B s.C s.E t (rankIndex s.P k) (rankIndex s.P i) code) :=
    encoded_record.mpr ⟨code,by unfold code; rw [hi_cp,hi_cp]; exact full_distinct s ia pr t l,rfl⟩
  obtain ⟨l',par,eq'⟩ := put_across s h act e ia pr m leg
  obtain ⟨sc,word',rows'⟩ := recode_rows s h e.right ia pr right (m:=l) (word:=w)
    (scalar:=integer a) eq'
  have out := rows.symm.trans (between.trans rows'.symm)
  exact alone ⟨l',restricted_of_fields s ia pr ⟨sc.symm,par.1,par.2,
    tr.chain word'.reverse,out.count,out.rows⟩⟩

#print axioms WordMatch.truncate
#print axioms recode_rows
#print axioms local_persists

end IU4102PreparedSplit
