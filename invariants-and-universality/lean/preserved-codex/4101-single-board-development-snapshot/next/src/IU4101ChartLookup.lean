import IU4101ChartRestriction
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


variable {i v : M.obj} {U V' : N M}

theorem retest {s : Setting M} (e : Related s d t a b) (U V' : N M) :
    Related s d t (withTests a U) (withTests b V') := by
  have sh := e.shape
  have sr := e.sr
  have rr := e.rr
  have adj := e.adj
  have parent := e.parent
  have mainEq := e.mainEq
  have fields := e.fields
  obtain ⟨sc,ml,pa,op,co,len⟩ := sh
  refine ⟨?_,?_,?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩ <;>
    simp only [withTests,sRank,rRank,lo_cp,hi_cp,IU4101RenderedRestrictionWords.datum,integer,
      parentPart,parentLabel,parentWord,recordPart,main,triples,oldTriple,liftedParent,parentRank] at * <;>
    assumption

abbrev full (s : Setting M) (d v : M.obj) (k : N M) := allPacket s.P s.L s.W s.B s.C s.E d v k

theorem full_ranks (va : M.mem v s.P.a) (pr : IU4102.succ i v) (d : M.obj) (k : N M) :
    sRank (full s d v k) = rankIndex s.P i ∧ rRank (full s d v k) = rankIndex s.P v := by
  have g := (packet_roster_actual (P:=s.P) (B:=s.B) (C:=s.C) (E:=s.E) (D:=d) s.trees).2 v va k
  exact ⟨g.2.1.trans (IU4101MixedWarmChild.before_eq_index s.trees.height va pr),g.2.2.1⟩

theorem full_related (e : Earlier s h d t v) (pr : IU4102.succ i v)
    (same : SameView (bookOf s h) d t v k l) : Related s d t (full s d v k) (full s t v l) := by
  obtain ⟨sr,rr⟩ := full_ranks s e.here pr d k
  obtain ⟨sr',rr'⟩ := full_ranks s e.here pr t l
  refine parse (sr.trans sr'.symm) (rr.trans rr'.symm) ?_ ?_
  · rw [sr,rr]
    have iv := IU4103.succMem pr
    have ia := s.trees.height.1 _ e.here _ iv
    exact ⟨(rank_index_actual ia).2,(rank_index_actual e.here).2,by
      rw [(rank_index_actual ia).1,(rank_index_actual e.here).1]; exact pr,e.left,e.right,e.below i iv⟩
  rw [rr]
  exact (successor_display s h pr d t k l).mp same

theorem lookup_forward (e : Earlier s h d t v) (pr : IU4102.succ i v)
    (same : SameView (bookOf s h) d t v k l) : lookups s h d t i v k l := by
  intro n m low
  have eq := retest (full_related s h e pr same)
    (hi (term (bookOf s h) d i n)) (hi (term (bookOf s h) t i m))
  have ans := restriction_cross eq
  have z : sRank (full s d v k) = rankIndex s.P i := (full_ranks s e.here pr d k).1
  have r := ans (by
    simp only [withTests,tests,sRank,lo_cp,hi_cp]
    unfold sRank at z
    rw [z]
    exact low.2)
  unfold answer
  dsimp only
  rw [low.1,r]

end IU4101Chart
