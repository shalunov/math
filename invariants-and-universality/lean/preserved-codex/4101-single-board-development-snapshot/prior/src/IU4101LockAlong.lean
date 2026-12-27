import IU4101LockTranslate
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

variable {B C E d t g : M.obj} {r u a b c e i j n : N M}
variable (s : Setting M) (h : Batch M) {f z : M.obj}

theorem is_child (d f : M.obj) (r j : N M) :
    lo (parentPart (rowPkt s d f r (S j))) ≠ 0 := by
  rw [rowPkt,along_succ,alongStep,(packet_at_fields _ _ _ _ _ _ _ _).2.2.1,ite_eq_right (sn j)]
  exact (lo_cp _ _).symm ▸ IU823FO.nz

theorem inherited_along (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (eq : Display s.P s.B s.C s.E d t (rungIndex s.P s.L r j)
       (rowPkt s d f r j) (rowPkt s t g r j)) :
    ParentDisplay s.P s.B s.C s.E d t (rowPkt s d f r (S j)) (rowPkt s t g r (S j)) := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  have le := IU4101LimitMessages.rung_mono s.trees.height s.trees.ladders diagram ar li (.inr (next j))
  have info := fun x y => along_exact s.P s.L s.B s.C s.E x y r (S j)
  obtain ⟨l₁,w₁,r₁⟩ := (info d f).2.2.2.2.2 j rfl
  obtain ⟨l₂,w₂,r₂⟩ := (info t g).2.2.2.2.2 j rfl
  exact inherited s.trees.height (rung_info s ar li j).1 (rung_info s ar li (S j)).1 le
    (info d f).2.1 (info t g).2.1 (is_child s d f r j) (is_child s t g r j)
    r₁ r₂ (l₁.trans (eq.1.trans l₂.symm)) (by unfold rowPkt; rw [w₁,w₂]; exact eq.2)

theorem one_rung (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (hop : Hop s d t (rungIndex s.P s.L r j))
    (atJ : read M g j.v = (shift s d t f r j).v)
    (pa : ParentDisplay s.P s.B s.C s.E d t (rowPkt s d f r j) (rowPkt s t g r j)) :
    Display s.P s.B s.C s.E d t (rungIndex s.P s.L r j) (rowPkt s d f r j) (rowPkt s t g r j) := by
  obtain ⟨pr,pre⟩ := rung_predecessor s.trees s.zero s.allocation ar li j
  have info := fun x y => along_exact s.P s.L s.B s.C s.E x y r j
  obtain ⟨a₁,a₂,a₃,_⟩ := info d f
  obtain ⟨b₁,b₂,b₃,_⟩ := info t g
  have v := (rung_info s ar li j).1
  rw [atJ,asN_v] at b₃
  have eq := a₃.trans ((twin_exact s hop _).trans b₃.symm)
  have go := display (a₁.trans b₁.symm) (a₂.trans b₂.symm)
    (by rw [a₁]; exact pr) (by rw [a₂]; exact v) (by rw [a₁,a₂]; exact .inl pre) pa eq
  rwa [a₂] at go

theorem along_display (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (hop : ∀ k : N M, k < n → Hop s d t (rungIndex s.P s.L r k))
    (vals : ∀ k : N M, k < n → read M g k.v = (shift s d t f r k).v)
    (jh : j < n) :
    Display s.P s.B s.C s.E d t (rungIndex s.P s.L r j) (rowPkt s d f r j) (rowPkt s t g r j) := by
  let F (k : N M) := k < n → Display s.P s.B s.C s.E d t (rungIndex s.P s.L r k)
    (rowPkt s d f r k) (rowPkt s t g r k)
  have dc : D (base M) (fun y => F (asN M y)) := by
    let k := Num.norm (V.root M)
    exact (k.lt (Num.const _)).imp (display_code s.P s.B s.C s.E d t
      (rung_index_code s.P s.L (Num.const r) k) (along_code s.P s.L s.B s.C s.E (V.const d) (V.const f) (Num.const r) k.s)
      (along_code s.P s.L s.B s.C s.E (V.const t) (V.const g) (Num.const r) k.s))
  apply D.ind (r:=F) dc _ _ j jh
  · intro less
    have root := fun x y => (along_exact s.P s.L s.B s.C s.E x y r 0).2.2.2.2.1 rfl
    exact one_rung s ar li (hop _ less) (vals _ less) (no_parent (root _ _) (root _ _))
  intro k ih less
  exact one_rung s ar li (hop _ less) (vals _ less)
    (inherited_along s ar li (ih (IU823FO.trans (next k) less)))

end IU4101Lock
