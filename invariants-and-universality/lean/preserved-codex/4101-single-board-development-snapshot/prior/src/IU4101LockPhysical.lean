import IU4101LockPath
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101CanonicalLimitRoster
open IU4101AlignedBottomFresh IU4101BottomWords IU4101CanonicalBottomBank IU4101CanonicalBottomMatches
open IU4101RecordKeyFilter IU4101ActualMixedChild IU4101MixedWarmChild IU4101FreshScalar
open IU4101ActualSuccessorNOR IU4101PhysicalPacketRoster IU4101UpperSemanticPlacement
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101PhysicalCandidate
open IU4101PhysicalLabelWord IU4101PhysicalInteger IU4101MixedPhysicalPlacement IU4101MixedTemplate
open IU4101FreshCanonicalChild IU4101RankLabelledDemands IU4101PhysicalLookupJoin
open IU4101CanonicalObservations IU4101CanonicalDemandTransfer IU4101FirstSuccessorRestriction
open IU4101LowerFamilyPlacement IU4101OrdinalRecordRoster
open IU4101MarkerSpine IU4101BottomOrdinalWire IU4101RawNameCircuit IU4101ZeroPrefix
open IU4101BottomPhysicalPlacement IU4101RestrictionSemanticCongruence IU4101UpperFieldRoster
open IU4101UpperOnlyPlacement IU4101LimitRungClasses
open IU4101LimitBranchInjective IU4101LimitFreeBranch IU4101OrdinalWords IU4101LimitEndpointPlacement
open IU4101PhysicalWordSemantics
open IU4101MarkerOwnership IU4101ParentWordLift IU4101SuccessorRecords
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}

variable {n r k l : N M} (s : Setting M) (h : Batch M) {D₀ d i b u old : M.obj}

theorem no_gap (a : Actual s h D₀) (hd : M.mem d s.P.X) (hy : M.mem y s.P.X) :
    ¬ Gap s.P s.L s.W (read M h.F d) y n := by
  rintro ⟨w,r,l,st,ar,_,_,rs,bad⟩
  by_cases pre : ∃ i, IU4102.succ i (rank s.P.I r)
  · obtain ⟨i,t⟩ := pre
    rcases successor_collision s h a hd st.1 ar t bad with ⟨j,p,f⟩|⟨b,_,_,f⟩
    · exact no_low s h a hd (s.trees.height.1 _ (active_mem ar) _ (IU4103.succMem p)) f
    · exact no_high s f
  rcases bad with ⟨_,bad⟩|⟨_,_,_,_,rel,_⟩
  · apply bad
    by_cases post : ∃ b, M.mem b s.P.a ∧ IU4102.succ (rank s.P.I r) b
    · obtain ⟨b,ba,order⟩ := post
      by_cases z : IU4102.void (rank s.P.I r)
      · exact bottom s h a hd hy st.1 ar z ba order (no_high s) n l
      exact limit s h a hd hy st.1 ar ⟨z,pre⟩ ba order (no_high s) rs
    obtain ⟨k,f,g,v⟩ := free_vertex s h a hd hy st.1 ar rs
    exact ⟨k,f,fun _ _ _ sp => (pre ⟨_,sp⟩).elim,
      fun _ _ hit sp => (post ⟨_,active_mem (st.1.2.2 _ _ hit),sp⟩).elim,g,v⟩
  · exact pre (tripleRankIsSucc s.P.H s.P.hw s.zero (s.allocation _ _ _ rel))

/-- Universal single-board strict extension. There is no local
placement, separation, regularity or higher-rank hypothesis. -/
theorem physical (a : Actual s h D₀) : PhysicalStep (contextOf s h) := by
  apply (physical_or_gap s h a).resolve_right
  rintro ⟨d,hd,j,y,c,yc,_,gap⟩
  exact no_gap s h a hd ((s.basis.rows c y).mp yc).1 gap

theorem hits_each (a : Actual s h D₀) : ¬ Miss s h :=
  physical_excludes_miss s h a (physical s h a)

theorem actual_finite (a : Actual s h D₀) :
    Local (contextOf s h) ∨ Unsettled (contextOf s h) := by
  by_cases bad : Unsettled (contextOf s h)
  · exact .inr bad
  exact .inl (local_of_leaves _ s.basis a.graph (control_of_numerical _ s.basis a.graph bad)
    (physical s h a))

end IU4101Lock
