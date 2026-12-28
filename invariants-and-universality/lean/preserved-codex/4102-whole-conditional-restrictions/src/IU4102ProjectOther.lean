import IU4102RestrictedHidden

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
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

open IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

open IU4101PhysicalCandidate IU4101OrdinalWords IU4101LimitActualPath IU4101TwoSortStage


/-- The restricted payload without the scalar and physical parent. -/
structure ContentMatch (s : Setting M) (H d t : M.obj) (u z a b : N M) : Prop where
  mainWord : WordMatch s H d t u z (main a) (main b)
  count : lo (keptAt s H d u a) = lo (keptAt s H t u b)
  rows : ∀ j, j < lo (keptAt s H d u a) →
    TripleMatch s H d t u z a b (look (keptAt s H d u a) j) (look (keptAt s H t u b) j)

section
variable {s} {y : N M}

theorem WordMatch.reverse (q : WordMatch s H d t u z a b) : WordMatch s H t d u z b a := by
  refine ⟨q.1.symm,fun j hj => ?_⟩
  have e := q.2 j (q.1.symm ▸ hj)
  exact ⟨e.1.symm,fun v hv => (e.2 v hv).symm⟩

theorem WordMatch.chain (q : WordMatch s H d t u z a b) (r : WordMatch s H t x u z b y) :
    WordMatch s H d x u z a y := by
  refine ⟨q.1.trans r.1,fun j hj => ?_⟩
  have e := q.2 j hj
  have f := r.2 j (q.1 ▸ hj)
  exact ⟨e.1.trans f.1,fun v hv => (e.2 v hv).trans (f.2 v hv)⟩

theorem ContentMatch.symm (q : ContentMatch s H d t u z a b) : ContentMatch s H t d u z b a := by
  refine ⟨q.mainWord.reverse,q.count.symm,fun j hj => ?_⟩
  have e := q.rows j (q.count.symm ▸ hj)
  exact ⟨e.1.symm,e.2.1.symm,e.2.2.reverse⟩

theorem ContentMatch.trans (q : ContentMatch s H d t u z a b) (r : ContentMatch s H t x u z b y) :
    ContentMatch s H d x u z a y := by
  refine ⟨q.mainWord.chain r.mainWord,q.count.trans r.count,fun j hj => ?_⟩
  have e := q.rows j hj
  have f := r.rows j (q.count ▸ hj)
  exact ⟨e.1.trans f.1,e.2.1.trans f.2.1,e.2.2.chain f.2.2⟩
end

theorem recode_content (hd : M.mem d s.P.X) (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (sub : M.sub H (alphabet (bookOf s h) d k)) {scalar : N M}
    (eq : realize s.P s.B s.C s.E d (full s d i n) =
      recordAt s.P s.B s.C s.E d (rankIndex s.P k) (rankIndex s.P i)
        (cp scalar (cp (main (full s d i m)) (triples (full s d i m))))) :
    integer (full s d i n) = scalar ∧ ContentMatch s H d d (rankIndex s.P k)
      (rankIndex s.P i) (full s d i n) (full s d i m) := by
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

/-- Move any unshared class to the requested parent with a fresh scalar.
A match on the other side would transfer back to the original parent. -/
theorem restricted_other (act : Actual s h D₀) (e : Earlier s h d t k)
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i) (one : LocalOnly s h d t k i) (m b : N M) :
    ∃ n : N M, Siblings M.omega s.P.a s.L s.W i m.v n.v ∧
      (¬ ∃ l, Restricted s (shared (bookOf s h) d t k) d t k i n l) ∧
      ∀ l, l < b → ¬ Restricted s (shared (bookOf s h) d t k) d d k i n l := by
  obtain ⟨r,no⟩ := one
  let a := full s d i r
  let nums := fun n => integer (full s d i n)
  have ok : Inside nums := graph_exists
    ((all_packet_code s.P s.L s.W s.B s.C s.E (V.const d) (V.const i)
      (Num.norm (V.root M))).hi.hi.hi.hi.lo)
  let value := S (stack nums b)
  have left := shared_left (bookOf s h) d t k
  have right := shared_right (bookOf s h) d t k
  obtain ⟨n,sib,eq⟩ := put_code s ia pr m value (main a) (triples a) (full_distinct s ia pr d r)
  obtain ⟨scalar,core⟩ := recode_content s h e.left ia pr left (m:=r) (n:=n) eq
  refine ⟨n,sib,?_,?_⟩
  · rintro ⟨l,nl⟩
    have fields := (restriction_iff_fields s h ia pr left right).mp nl
    let c := full s t i l
    let code := cp (integer a) (cp (main c) (triples c))
    have leg : LogicalRecord s.P s.B s.C s.E t (rankIndex s.P k) (rankIndex s.P i)
        (recordAt s.P s.B s.C s.E t (rankIndex s.P k) (rankIndex s.P i) code) := by
      exact encoded_record.mpr ⟨code,by unfold code; rw [hi_cp,hi_cp]; exact full_distinct s ia pr t l,rfl⟩
    obtain ⟨l',par,eq'⟩ := put_across s h act e ia pr r leg
    obtain ⟨sc,core'⟩ := recode_content s h e.right ia pr right (m:=l) (n:=l') eq'
    have mid : ContentMatch s (shared (bookOf s h) d t k) d t (rankIndex s.P k)
        (rankIndex s.P i) (full s d i n) c := ⟨fields.mainWord,fields.count,fields.rows⟩
    have out := core.symm.trans (mid.trans core'.symm)
    exact no ⟨l',restricted_of_fields s ia pr ⟨sc.symm,par.1,par.2,out.mainWord,out.count,out.rows⟩⟩
  intro l lb same
  have ee := ((restriction_iff_fields s h ia pr left left).mp same).scalar
  have ev : nums l = value := ee.symm.trans scalar
  exact nlt (IU4101LookupBank.stack_traces_bound ok lb) (by rw [ev]; exact next _)

#print axioms recode_content
#print axioms restricted_other
end IU4102PreparedSplit
