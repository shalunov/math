import IU4101UpperFieldRoster
import IU4101UpperRecordReadback
import IU4101PhysicalLookupJoin

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101RawPayload IU4101ActualSuccessorNOR
open IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101UpperRenderedWord
open IU4101UpperWordRoster IU4101UpperFieldRoster IU4101UpperRecordReadback IU4101PhysicalLookupJoin
open IU4101AllKeysRetained IU4101SuccessorRecords IU4102.Native Classical
noncomputable section
namespace IU4101UpperSemanticPlacement
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 95000000
set_option maxRecDepth 19000

def SemanticWord (P : RawPlan M) (B C E D : M.obj) (r a b : N M) :=
  lo a = lo b ∧ ∀ i : N M, i < lo a → symbolAt P B C E D r (look a i) = symbolAt P B C E D r (look b i)

structure SemanticRecord (P : RawPlan M) (B C E D : M.obj) (q p : N M) : Prop where
  scalar : integer q = integer p
  parentPresence : lo (parentPart q) = 0 ↔ lo (parentPart p) = 0
  parentFields : lo (parentPart q) ≠ 0 → parentLabel q = parentLabel p ∧
    SemanticWord P B C E D (rRank q) (liftedParent P q) (liftedParent P p)
  mainWord : SemanticWord P B C E D (rRank q) (main q) (main p)
  tripleLength : lo (triples q) = lo (triples p)
  tripleFields : ∀ i : N M, i < lo (triples q) →
    let a := look (triples q) i
    let b := look (triples p) i
    keyAt P B C E D (sRank q) a = keyAt P B C E D (sRank p) b ∧ lo (hi a) = lo (hi b) ∧
      SemanticWord P B C E D (rRank q) (hi (hi a)) (hi (hi b))

theorem actual_word_reflects {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (pZ : IU4102.val T (rank P.I r) (plane P T r))
    {w U a b : N M} (aw : Hits (allWords P w) a) (bw : Hits (allWords P w) b)
    (all : ∀ k : N M, Hits (completeTestWord P T B C E D s r w) k → Hits U k)
    (same : wordRender P T B C E D (packet s r U a) = wordRender P T B C E D (packet s r U b)) :
    SemanticWord P B C E D r a b := by
  have len (v : N M) : lo (wordRender P T B C E D (packet s r U v)) = lo v := by
    simpa only [packet,IU4101RenderedRestrictionWords.datum,hi_cp] using (word_render_read P T B C E D (packet s r U v)).1
  have l := (len a).symm.trans ((congrArg lo same).trans (len b))
  refine ⟨l,fun i hi => Classical.byContradiction fun ne => ?_⟩
  obtain ⟨j,jU,jj⟩ := all _ (test_word_has_pair P T B C E D s r w aw bw)
  have h : ∃ i, Split P B C E D r a b i := ⟨i,hi,l ▸ hi,ne⟩
  obtain ⟨ai,bi,d⟩ := first_split_read h
  have x := real_split_witness diagram tw lad ha dx sa ra sr pZ d
  exact rendered_word_split sa ra sr ai bi (x.imp id (fun z => ⟨j,jU,jj.symm ▸ z⟩)) same

@[simp] theorem s_test (q U : N M) : sRank (withTests q U) = sRank q := by
  simp only [withTests,sRank,lo_cp]
@[simp] theorem r_test (q U : N M) : rRank (withTests q U) = rRank q := by
  simp only [withTests,rRank,hi_cp,lo_cp]
@[simp] theorem read_test (q U : N M) : tests (withTests q U) = U := by
  simp only [withTests,tests,hi_cp,lo_cp]
@[simp] theorem data_test (q U : N M) :
    IU4101RenderedRestrictionWords.datum (withTests q U) = IU4101RenderedRestrictionWords.datum q := by
  simp only [withTests,IU4101RenderedRestrictionWords.datum,hi_cp]
@[simp] theorem parent_test (q U : N M) : parentPart (withTests q U) = parentPart q := by
  simp only [parentPart,data_test]
@[simp] theorem integer_test (q U : N M) : integer (withTests q U) = integer q := by
  simp only [integer,recordPart,data_test]
@[simp] theorem main_test (q U : N M) : main (withTests q U) = main q := by
  simp only [main,recordPart,data_test]
@[simp] theorem triples_test (q U : N M) : triples (withTests q U) = triples q := by
  simp only [triples,recordPart,data_test]
@[simp] theorem lifted_test (P : RawPlan M) (q U : N M) :
    liftedParent P (withTests q U) = liftedParent P q := by
  simp only [liftedParent,parentRank,parentWord,parent_test,r_test]
theorem put_test (q U a : N M) : putWord (withTests q U) a = packet (sRank q) (rRank q) U a := by
  simp only [putWord,s_test,r_test,read_test,packet]

/-- One actual generated finite word of original lower tests separates
all distinct upper semantic records, not just their main words.
Their ordered keys, integers and parent data are read in place,
and all three families of emitted words reflect every old letter. -/
theorem physical_upper_reflects {P : RawPlan M} {L C E Q W T A₀ G K M' B F' SS Y p D : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K M' P.X B F' SS Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L)
    (ha : IU4102.ord P.a) (dx : M.mem D P.X) {s r : N M} (sa : active P s) (ra : active P r)
    (sr : IU4102.succ (rank P.I s) (rank P.I r)) (pZ : IU4102.val T (rank P.I r) (plane P T r))
    {w U i j : N M} (hI : i < lo w) (hJ : j < lo w)
    (si : sRank (look w i) = s) (sj : sRank (look w j) = s)
    (ri : rRank (look w i) = r) (rj : rRank (look w j) = r)
    (all : ∀ k : N M, Hits (completeTestWord P T B C E D s r w) k → Hits U k)
    (same : restriction P T B C E D (withTests (look w i) U) =
      restriction P T B C E D (withTests (look w j) U)) :
    SemanticRecord P B C E D (look w i) (look w j) := by
  have keys (k : N M) (kw : k < lo w) :
      AllKeys P B C E D (withTests (look w k) U) := by
    unfold AllKeys
    simp only [triples_test,read_test,s_test]
    intro t ht
    obtain ⟨v,vu,vr⟩ := all _ (test_word_has_keys P T B C E D s r w kw ht)
    exact ⟨v,vu,by simp only [keyAt,vr]⟩
  have ks := keys i hI
  have kt := keys j hJ
  have sq : active P (sRank (withTests (look w i) U)) := by simpa only [s_test,si] using sa
  have sp : sRank (withTests (look w i) U) = sRank (withTests (look w j) U) := by simp only [s_test,si,sj]
  have to := physical_upper_readback sq sp (by simp only [read_test]) ks kt same
  have wi := all_word_names P hI
  have wj := all_word_names P hJ
  have refl {a b : N M} (ah : Hits (allWords P w) a) (bh : Hits (allWords P w) b)
      (eq : wordRender P T B C E D (putWord (withTests (look w i) U) a) =
        wordRender P T B C E D (putWord (withTests (look w j) U) b)) :
      SemanticWord P B C E D (rRank (look w i)) a b := by
    rw [put_test,put_test,si,sj,ri,rj] at eq
    rw [ri]
    exact actual_word_reflects diagram tw lad ha dx sa ra sr pZ ah bh all eq
  refine ⟨by simpa only [integer_test] using to.scalar,?_,?_,?_,?_,?_⟩
  · simpa only [parent_test] using to.parent.1
  · intro pn
    have h := to.parent.2 (by simpa only [parent_test] using pn)
    exact ⟨by simpa only [parentLabel,parent_test] using h.1,
      refl wi.2.1 wj.2.1 (by simpa only [lifted_test] using h.2)⟩
  · exact refl wi.1 wj.1 (by simpa only [main_test] using to.mainWord)
  · simpa only [triples_test] using to.tripleLength
  · intro k hk
    have q := to.tripleFields k (by simpa only [triples_test] using hk)
    have l : lo (triples (look w i)) = lo (triples (look w j)) := by
      simpa only [triples_test] using to.tripleLength
    exact ⟨by simpa only [s_test,triples_test] using q.1,
      by simpa only [triples_test] using q.2.1,
      refl (wi.2.2 k hk) (wj.2.2 k (l ▸ hk)) (by simpa only [triples_test] using q.2.2)⟩

end IU4101UpperSemanticPlacement
