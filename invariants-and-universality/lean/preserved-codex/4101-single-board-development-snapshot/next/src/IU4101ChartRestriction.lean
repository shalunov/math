import IU4101ChartUnpack
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101TypedGuardTests IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords
open IU4101PhysicalFreeze IU4101CoreRequestSequence IU4101SingleMatching IU4101SingleTreeDock
open IU4101TemporaryTreeCompletion IU4101MatchingCertificate IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
open IU4101FiniteRenderBorel IU4101CircuitExtension IU4101UniformRawLeaf
open IU4101LimitRungClasses IU4101UniformRankEquations IU4101MarkerSpine IU4101LookupPoolAlignment
noncomputable section
namespace IU4101Chart
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

variable (s : Setting M) (h : Batch M) {D₀ d t x y : M.obj} {a b r k l n m j : N M}


variable {s : Setting M} {u U V' : N M}

theorem key_cross (test : Cross s.P s.B s.C s.E d t u U V')
    (key : symbolAt s.P s.B s.C s.E d u a = symbolAt s.P s.B s.C s.E t u b) :
    key_positions s.P s.B s.C s.E d (cp u (cp U a)) = key_positions s.P s.B s.C s.E t (cp u (cp V' b)) := by
  unfold key_positions
  simp only [lo_cp,hi_cp]
  rw [← test.1]
  apply positions_congr_inside (eq_key_code s.P s.B s.C s.E (V.const d) (Num.const _))
    (eq_key_code s.P s.B s.C s.E (V.const t) (Num.const _))
  intro j hj
  simp only [eqKey,lo_cp,hi_cp,key,test.2 j hj]

theorem retained_cross (e : Related s d t a b) (test : Cross s.P s.B s.C s.E d t (sRank a) (tests a) (tests b)) :
    retainedList s.P s.B s.C s.E d a = retainedList s.P s.B s.C s.E t b := by
  unfold retainedList retained
  simp only [retainedInput,hi_cp]
  rw [← e.shape.count]
  apply positions_congr_inside (kept_hit_code s.P s.B s.C s.E (V.const d) (Num.const _))
    (kept_hit_code s.P s.B s.C s.E (V.const t) (Num.const _))
  intro j hj
  have key := (e.fields j hj).1
  unfold oldTriple at key
  simp only [keptHit,lo_cp,hi_cp,← e.sr]
  unfold IU4101RecordKeyFilter.Seen
  constructor
  · rintro ⟨sa,i,hi,g⟩
    exact ⟨sa,i,test.1 ▸ hi,key.symm.trans (g.trans (test.2 i hi))⟩
  · rintro ⟨sa,i,hi,g⟩
    have je : i < lo (tests a) := test.1.symm ▸ hi
    exact ⟨sa,i,je,key.trans (g.trans ((test.2 i je).symm))⟩

theorem kept_cross (e : Related s d t a b) (test : Cross s.P s.B s.C s.E d t (sRank a) (tests a) (tests b)) :
    keptRows s.P s.T s.B s.C s.E d a = keptRows s.P s.T s.B s.C s.E t b := by
  have list := retained_cross e test
  unfold keptRows
  simp only [hi_cp]
  rw [← list]
  apply collected (render_triple_code s.P s.T s.B s.C s.E)
  intro i ih
  let j := look (retainedList s.P s.B s.C s.E d a) i
  have jb : j < lo (triples a) := retained_bounded ih
  have key := key_cross test (e.fields j jb).1
  have wr := render_equal e.adj test (e.fields j jb).2
  have scalar := (e.shape.lengths j jb).1
  simp only [renderTriple,entryKeyInput,entryWordInput,entryOld,IU4101PhysicalRecordRestriction.original,
    putWord,lo_cp,hi_cp,← e.sr,← e.rr]
  exact congr (congrArg cp key) (congr (congrArg cp scalar) wr)

theorem restriction_cross (e : Related s d t a b) (test : Cross s.P s.B s.C s.E d t (sRank a) (tests a) (tests b)) :
    restriction s.P s.T s.B s.C s.E d a = restriction s.P s.T s.B s.C s.E t b := by
  have words {p q : N M} (eq : Cross s.P s.B s.C s.E d t (rRank a) p q) :
      wordRender s.P s.T s.B s.C s.E d (putWord a p) = wordRender s.P s.T s.B s.C s.E t (putWord b q) := by
    simpa only [render,IU4101UpperRenderedWord.packet,putWord,e.sr,e.rr] using render_equal e.adj test eq
  have parent : renderParent s.P s.T s.B s.C s.E d a = renderParent s.P s.T s.B s.C s.E t b := by
    unfold renderParent
    by_cases ha : lo (parentPart a) = 0
    · rw [ite_eq_left ha,ite_eq_left (e.shape.parent.mp ha)]
    rw [ite_eq_right ha,ite_eq_right (mt e.shape.parent.mpr ha),(e.shape.optional ha).1,words (e.parent ha)]
  unfold restriction
  rw [e.shape.scalar,parent,words e.mainEq,kept_cross e test]

end IU4101Chart
