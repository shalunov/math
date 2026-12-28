import IU4102RestrictedKind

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

open IU4101FiniteRenderBorel IU4101NumericBorel IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101RenderVectors Classical
open IU4101UpperRenderedWord IU4101ActualSuccessorNOR IU4101PhysicalLabelWord
open IU4101SuccessorAlphabet IU4101MarkerSpine IU4101DepthSort
variable {a b u z j : N M}

theorem collect_ext {f : M.obj → N M → N M} (df : Internal f) {a b n m : N M}
    (len : lo (collect f d a n) = lo (collect f t b m))
    (each : ∀ j, j < lo (collect f d a n) →
      look (collect f d a n) j = look (collect f t b m) j) :
    collect f d a n = collect f t b m := by
  rw [collect_length df,collect_length df] at len
  subst m
  apply collected df
  intro j hj
  have e := each j (by rw [collect_length df]; exact hj)
  rwa [collect_read df _ _ _ _ hj,collect_read df _ _ _ _ hj] at e

theorem letter_render_match (au : active s.P u) (az : active s.P z)
    (pr : IU4102.succ (rank s.P.I u) (rank s.P.I z)) (on : Within s H d u U)
    (test : Cross s.P s.B s.C s.E d t u U V') (eq : LetterMatch s H d t u z a b) :
    atomAt s d u z U a = atomAt s t u z V' b := by
  have rd := atom_read s au az pr
  have tagEq := (rd d U a).2.1.trans (eq.1.trans (rd t V' b).2.1.symm)
  have len := (rd d U a).2.2.1.trans (test.1.trans (rd t V' b).2.2.1.symm)
  have digits (j : N M) (hj : j < lo (hi (atomAt s d u z U a))) :
      look (hi (atomAt s d u z U a)) j = look (hi (atomAt s t u z V' b)) j := by
    rw [(rd d U a).2.2.1] at hj
    rw [(rd d U a).2.2.2 _ hj,(rd t V' b).2.2.2 _ (test.1 ▸ hj),← test.2 _ hj]
    exact eq.2 _ (on _ hj)
  simp only [atomAt,letterRender,lo_cp,hi_cp] at tagEq len digits ⊢
  exact congr (congrArg cp tagEq) (collect_ext (cell_code s.P s.T s.B s.C s.E) len digits)

theorem word_render_match (au : active s.P u) (az : active s.P z)
    (pr : IU4102.succ (rank s.P.I u) (rank s.P.I z)) (on : Within s H d u U)
    (test : Cross s.P s.B s.C s.E d t u U V') (eq : WordMatch s H d t u z a b) :
    render s d u z U a = render s t u z V' b := by
  apply collect_ext (letter_of_code s.P s.T s.B s.C s.E)
  · exact (render_read s d u z U a).1.trans (eq.1.trans (render_read s t u z V' b).1.symm)
  change ∀ j, j < lo (render s d u z U a) →
    look (render s d u z U a) j = look (render s t u z V' b) j
  rw [(render_read s d u z U a).1]
  intro j hj
  rw [(render_read s d u z U a).2 j hj,(render_read s t u z V' b).2 j (eq.1 ▸ hj)]
  exact letter_render_match s au az pr on test (eq.2 j hj)

def KeptBy (s : Setting M) (H d : M.obj) (u a j : N M) : Prop :=
  M.mem (symbolAt s.P s.B s.C s.E d u (lo (oldTriple a j))) H

def keptAt (s : Setting M) (H d : M.obj) (u a : N M) :=
  positions (KeptBy s H d u a) (lo (triples a))

theorem kept_by_code (H d : M.obj) (u a : N M) : TestCode (KeptBy s H d u a) :=
  fun j => (symbol_at_code s.P s.B s.C s.E (V.const d) (Num.const u)
    ((Num.const (triples a)).look j).lo).mem (V.const H)

theorem retained_at (au : active s.P u) (sr : sRank a = u) (d : M.obj) (U : N M) :
    retainedList s.P s.B s.C s.E d (withTests a U) =
      filterIndex s.P s.B s.C s.E d u U (triples a) := by
  unfold retainedList
  rw [retained_exact]
  · simp only [retainedInput,withTests,sRank,tests,triples,recordPart,
      IU4101RenderedRestrictionWords.datum,lo_cp,hi_cp]
    exact congrArg (fun y => filterIndex s.P s.B s.C s.E d y U (triples a)) sr
  simp only [retainedInput,withTests,sRank,lo_cp]
  unfold sRank at sr
  exact sr.symm ▸ au

def displayedRow (s : Setting M) (d : M.obj) (u z U a j : N M) :=
  cp (keyPlaces s d u U (lo (oldTriple a j)))
     (cp (lo (hi (oldTriple a j))) (render s d u z U (hi (hi (oldTriple a j)))))

theorem rows_read (au : active s.P u) (sr : sRank a = u) (rr : rRank a = z)
    (d : M.obj) (U : N M) :
    let w := filterIndex s.P s.B s.C s.E d u U (triples a)
    lo (rowsOf s d a U) = lo w ∧
      ∀ j, j < lo w → look (rowsOf s d a U) j = displayedRow s d u z U a (look w j) := by
  have read := kept_rows_read s.P s.T s.B s.C s.E d (withTests a U)
  rw [retained_at s au sr] at read
  refine ⟨read.1,fun j hj => ?_⟩
  rw [rowsOf,read.2 j hj]
  subst u z
  simp only [displayedRow,renderTriple,entryKeyInput,entryWordInput,entryOld,
    IU4101PhysicalRecordRestriction.original,putWord,lo_cp,hi_cp,keyPlaces,render,
    IU4101UpperRenderedWord.packet,oldTriple,triples,recordPart,tests,
    sRank,rRank,IU4101RenderedRestrictionWords.datum,withTests]

def TripleMatch (s : Setting M) (H d t : M.obj) (u z a b m n : N M) : Prop :=
  symbolAt s.P s.B s.C s.E d u (lo (oldTriple a m)) =
    symbolAt s.P s.B s.C s.E t u (lo (oldTriple b n)) ∧
  lo (hi (oldTriple a m)) = lo (hi (oldTriple b n)) ∧
  WordMatch s H d t u z (hi (hi (oldTriple a m))) (hi (hi (oldTriple b n)))

/-- The restriction by name retains the scalar, optional parent and its
label, the main word, and only the triples keyed in H, in original order. -/
structure RestrictionMatch (s : Setting M) (H d t : M.obj) (u z a b : N M) : Prop where
  scalar : integer a = integer b
  absent : lo (parentPart a) = 0 ↔ lo (parentPart b) = 0
  parent : lo (parentPart a) ≠ 0 → parentLabel a = parentLabel b ∧
    WordMatch s H d t u z (liftedParent s.P a) (liftedParent s.P b)
  mainWord : WordMatch s H d t u z (main a) (main b)
  count : lo (keptAt s H d u a) = lo (keptAt s H t u b)
  rows : ∀ j, j < lo (keptAt s H d u a) →
    TripleMatch s H d t u z a b (look (keptAt s H d u a) j) (look (keptAt s H t u b) j)

#print axioms letter_render_match
#print axioms word_render_match
#print axioms rows_read
end IU4102PreparedSplit
