import IU4102SplitScalar
import IU4102MixedTable

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}
variable {l' m' b₀ b₁ : N M}
open IU4101OrderedNumericWords IU4101PhysicalPacketRoster IU4101RankLabelledDemands IU4101LookupBank
open IU4101PhysicalLookupJoin IU4101MarkerSpine IU4101RecordKeyFilter
variable {H : M.obj} {template δ label part cap val' V' : N M}
variable (s : Setting M) (h : Batch M)
open IU4101BottomBoard IU4101AlignedBottomFresh IU4101BottomWords IU4101CanonicalBottomBank
open IU4101CanonicalBottomMatches IU4101BottomPhysicalPlacement IU4101ZeroPrefix
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101LimitEndpointPlacement IU4101PhysicalWordSemantics IU4101PhysicalLabelWord
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101ActualMixedChild
open IU4101FreshScalar IU4101MixedPhysicalPlacement IU4101MixedTemplate IU4101PhysicalInteger
open IU4101CanonicalDemandTransfer IU4101FirstSuccessorRestriction IU4101UpperSemanticPlacement
open IU4101PhysicalCandidate IU4101ActualSuccessorNOR IU4101OrdinalWords
open IU4101RecordPayloadIdentity IU4101MarkerOwnership IU4101SuccessorRecords
set_option maxHeartbeats 87000000
set_option maxRecDepth 22000


theorem splitSuccessor (act : Actual s h D₀)
    (e : Earlier s h d₀ d₁ (rank s.P.I r)) (ki : IU4102.succ (rank s.P.I r) i)
    (_hy : M.mem Y s.P.X) (sh : Shape s w) (sv : Shape s v) (ar : active s.P r)
    (mixed : MixedTable s h d₀ d₁ (rank s.P.I r) i (shared (bookOf s h) d₀ d₁ (rank s.P.I r))
      w v Y Z l l')
    (extra : Over s (shared (bookOf s h) d₀ d₁ (rank s.P.I r)) d₀ (rank s.P.I r) δ)
    (pk : IU4102.succ p (rank s.P.I r)) (n b₀ : N M) :
    SplitFit s h d₀ d₁ Y Z n w v r b₀ l l' δ := by
  obtain ⟨W,good,run⟩ := mixed
  obtain ⟨L,onL,tests⟩ := splitLowerTests s h act e pk ki w
  obtain ⟨q,sib,over,keep⟩ := splitTemplate s h e pk
    (within_append s (within_append s extra good) onL) b₀
  obtain ⟨U',uv⟩ := sharedCopy s h over
  let a := full s d₀ (rank s.P.I r) q
  have test : Separated (splitLow s h d₀ p i q w r l Y) :=
    tests q (fun _ o => keep _ (occurs_append s o)) _
  let cap := scalarBound s.P s.L s.W s.B s.C s.E d₀ (rank s.P.I r) w
  obtain ⟨y,_,big,down,obs,obs'⟩ := run _ _ uv
    (fun _ o => mainContained s _ (keep _ (occurs_left s (occurs_append s o))))
    (hi (physicalLabel a)) 0 cap r _ (adjDifferent s ar ki) test (splitLowSide s h _ _ _ _ _ _ _ _)
  obtain ⟨m,sib',fresh,dn,lab,sem⟩ := splitScalar s h act e.left sh ar pk q big down
  rw [rank_index_read ar] at uv keep
  exact splitFinish s h act e ki sh sv ar (sib.trans sib')
    (successor_vertex ⟨_,pk⟩ fresh) dn lab sem uv
    (fun _ o => mainContained s _ (keep _ (occurs_left s (occurs_left s o)))) obs obs'

theorem splitCandidate (act : Actual s h D₀)
    (e : Earlier s h d₀ d₁ (rank s.P.I r)) (ki : IU4102.succ (rank s.P.I r) i)
    (hy : M.mem Y s.P.X) (sh : Shape s w) (sv : Shape s v) (ar : active s.P r)
    (mixed : MixedTable s h d₀ d₁ (rank s.P.I r) i (shared (bookOf s h) d₀ d₁ (rank s.P.I r))
      w v Y Z l l')
    (extra : Over s (shared (bookOf s h) d₀ d₁ (rank s.P.I r)) d₀ (rank s.P.I r) δ)
    (rs : Rungs s.P s.L s.W Y n w r l) (b₀ : N M) :
    SplitFit s h d₀ d₁ Y Z n w v r b₀ l l' δ := by
  by_cases zr : IU4102.void (rank s.P.I r)
  · exact splitGround s h act e ki hy sh sv ar mixed extra zr n b₀
  by_cases suc : ∃ p, IU4102.succ p (rank s.P.I r)
  · obtain ⟨p,pk⟩ := suc
    exact splitSuccessor s h act e ki hy sh sv ar mixed extra pk n b₀
  exact splitLimit s h act e ki hy sh sv ar mixed extra ⟨zr,suc⟩ rs b₀

theorem splitWithDemand (act : Actual s h D₀)
    (e : Earlier s h d₀ d₁ (rank s.P.I r)) (ki : IU4102.succ (rank s.P.I r) i)
    (hy : M.mem Y s.P.X) (sh : Shape s w) (sv : Shape s v) (ar : active s.P r)
    (demand : UpperDemand s d₀ d₁ (rank s.P.I r) i (shared (bookOf s h) d₀ d₁ (rank s.P.I r))
      w v Y Z l l')
    (extra : Over s (shared (bookOf s h) d₀ d₁ (rank s.P.I r)) d₀ (rank s.P.I r) δ)
    (rs : Rungs s.P s.L s.W Y n w r l) (b₀ : N M) :
    SplitFit s h d₀ d₁ Y Z n w v r b₀ l l' δ := by
  refine splitCandidate s h act e ki hy sh sv ar ?_ extra rs b₀
  by_cases ia : M.mem i s.P.a
  · exact mixedTable s h act e.left e.right ki ia
      (fun _ hx => ((shared_iff _ _ _ _ _).mp hx).1)
      (fun _ hx => ((shared_iff _ _ _ _ _).mp hx).2) demand
  exact mixedTableAbsent s h act ia sh sv

#print axioms splitSuccessor
#print axioms splitCandidate
#print axioms splitWithDemand
end IU4102Physical
