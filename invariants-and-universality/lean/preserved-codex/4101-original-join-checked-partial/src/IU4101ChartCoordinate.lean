import IU4101ChartReflection
open IU4101LimitMarkerDigits IU4101LimitActualDigits IU4101LimitAlphabet IU4101LimitFreeBranch
open IU4101LimitBranchInjective IU4101LimitMessages IU4101CanonicalPaths IU4101LimitActualPath

open IU4101DepthSort
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands
open IU4101UpperSemanticPlacement IU4101LookupBank IU4101TwoSortSeparation IU4101PhysicalInteger IU4101OrdinalWords
open IU4101FreshCanonicalChild IU4101PhysicalCandidate IU4101OrdinalRecordRoster IU4101PhysicalWordSemantics
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101BottomPhysicalPlacement
open IU4101LimitFreshSlot IU4101CanonicalBottomBank IU4101BottomBoard IU4101PhysicalRecordRestriction IU4101UpperFieldRoster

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



variable {u v : N M}

theorem roots (r a b : N M) :
    ActualRoot s.P s.B s.C s.E d r a = ActualRoot s.P s.B s.C s.E t r b ↔
    valueClass s.B s.C s.E d (rank s.P.I r) a = valueClass s.B s.C s.E t (rank s.P.I r) b := by
  rw [ActualRoot,ActualRoot,ordered_eq,ordered_eq,and_iff_right rfl,and_iff_right rfl]
  rfl

theorem root_digits (hr : Lim s r) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X) (a b : N M) :
    (∀ j, actualDigit s.P s.L s.W s.B s.C s.E d r a j =
      actualDigit s.P s.L s.W s.B s.C s.E t r b j) ↔
    ActualRoot s.P s.B s.C s.E d r a = ActualRoot s.P s.B s.C s.E t r b := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  rw [roots s,limit_test s (active_mem hr.1) hr.2 hd ht]
  apply forall_congr'
  intro j
  rw [digit_is_root s.trees.height s.trees.ladders diag hr.1 hr.2,
    digit_is_root s.trees.height s.trees.ladders diag hr.1 hr.2,roots s,
    (rung_actual s.trees.height s.trees.ladders diag hr.1 hr.2 j).2.2]
  rfl

theorem marker_digits (hr : Lim s r) (au : active s.P u) (ur : M.mem (rank s.P.I u) (rank s.P.I r))
    (d t : M.obj) (a b : N M) :
    (∀ j, IU4101LimitMarkerDigits.digit s.P s.L s.B s.C s.E d u r a j = IU4101LimitMarkerDigits.digit s.P s.L s.B s.C s.E t u r b j) ↔
    symbolAt s.P s.B s.C s.E d u a = symbolAt s.P s.B s.C s.E t u b := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  let j := firstRung s.P s.L u r
  have rv := rung_actual s.trees.height s.trees.ladders diag hr.1 hr.2 j
  have rel : IU4102.le (rank s.P.I u) (rank s.P.I (rungIndex s.P s.L r j)) := by
    rw [rv.2.2]
    exact (first_rung_exact s.trees.ladders diag hr.1 hr.2 ur).1
  constructor
  · intro ac
    apply (cross_lift s.trees.height au rv.2.1 rel).mp
    simpa only [j,IU4101LimitMarkerDigits.digit,ite_eq_left] using ac j
  intro ac n
  by_cases e : n = j
  · subst n
    simpa only [j,IU4101LimitMarkerDigits.digit,ite_eq_left] using (cross_lift s.trees.height au rv.2.1 rel).mpr ac
  have ra := (IU4101Lock.rung_info s hr.1 hr.2 n).1
  rw [IU4101LimitMarkerDigits.digit,IU4101LimitMarkerDigits.digit,ite_eq_right e,ite_eq_right e,dummy_exact ra,dummy_exact ra]

theorem marker_owner (hr : Lim s r) (au : active s.P u) (av : active s.P v)
    (ur : M.mem (rank s.P.I u) (rank s.P.I r)) (vr : M.mem (rank s.P.I v) (rank s.P.I r))
    (eq : markAt s.P s.B s.C s.E d u r a = markAt s.P s.B s.C s.E t v r b) : u = v := by
  rw [mark_read au hr.1 (.inr ⟨hr.2,ur⟩),mark_read av hr.1 (.inr ⟨hr.2,vr⟩)] at eq
  have path := snoc_path_eq.mp (op_inj eq).1
  have src := normalized_legal au a
  exact src.ends.symm.trans ((head_eq_of_path src.nonempty path).trans (normalized_legal av b).ends)

end IU4101Chart
