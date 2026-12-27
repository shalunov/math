import IU4101LockLocal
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

variable {r k l n j : N M} (s : Setting M) (h : Batch M) {D₀ d t i v : M.obj}

theorem some_assignment (ar : active s.P r) :
    ∃ par f, Assigned s d r par f := by
  by_cases free : unaddressed s.P.a s.L (rank s.P.I r)
  · exact ⟨_,_,assign_unaddressed s free ar⟩
  unfold unaddressed at free
  obtain ⟨u,m,ua,rel⟩ := Classical.byContradiction free
  have mw : M.mem m M.omega := by
    have lim := (IU4103.typed s.trees.ladders.1 rel.choose_spec.1).1.2
    exact (s.trees.spaced.omegaSlots u ua lim m).mp ⟨_,rel⟩
  let j : N M := ⟨m,mw⟩
  have mp := (built_graph j.v (P:=IU4102.el M.omega) (V.const (0 : N M).v)
    (fun _ _ => (0 : N M).ok)).1
  obtain ⟨par,hp⟩ := assign_addressed (d:=d) s ar (j:=j) ua rel mp
  exact ⟨par,_,hp⟩

def Occurs (s : Setting M) (d : M.obj) (r w : N M) (v : M.obj) :=
  ∃ j : N M, j < lo w ∧ symbolAt s.P s.B s.C s.E d r (look w j) = v

theorem occurs_single (u : N M) :
    Occurs s d r (single u) (symbolAt s.P s.B s.C s.E d r u) :=
  ⟨0,by rw [single_len]; exact next 0,by rw [single_read]⟩

theorem occurs_append {a b : N M} (o : Occurs s d r b v) :
    Occurs s d r (append a b) v := by
  obtain ⟨j,hj,eq⟩ := o
  obtain ⟨l,lh,e⟩ := (append_members a b _).mpr (.inr ⟨j,hj,rfl⟩)
  exact ⟨l,lh,by rw [e,eq]⟩

theorem occurs_semantic {a b : N M}
    (e : SemanticWord s.P s.B s.C s.E d r a b) (o : Occurs s d r b v) :
    Occurs s d r a v := by
  obtain ⟨j,hj,eq⟩ := o
  have hh : j < lo a := e.1.symm ▸ hj
  exact ⟨j,hh,(e.2 j hh).trans eq⟩

theorem occurs_successor (ar : active s.P r) (pre : IU4102.succ i (rank s.P.I r)) (u : N M) :
    ∃ k, Occurs s d r (hi (term (bookOf s h) d (rank s.P.I r) k)) (symbolAt s.P s.B s.C s.E d r u) := by
  obtain ⟨par,f,assign⟩ := some_assignment (d:=d) s ar
  have fs := word_at_spec s.P s.B s.C s.E d r (single u)
  obtain ⟨x,fx,eq⟩ := first_for_record (no_triples_record (s:=beforeRank s.P r) fs.1 0)
  have eq1 := (op_inj (op_inj eq).2)
  have len := N.ext (op_inj eq1.1).1
  have wd := (op_inj eq1.1).2
  have nr := N.ext (op_inj eq1.2).1
  obtain ⟨j,ej⟩ := assign x fx 0
  let a := IU4101PhysicalPacketRoster.packet (beforeRank s.P r) r par x
  have h1 : main a = lo (hi x) := by
    simp only [a,main,recordPart,IU4101RenderedRestrictionWords.datum,IU4101PhysicalPacketRoster.packet,hi_cp]
  have h2 : lo (triples a) = 0 := by
    simpa only [a,triples,recordPart,IU4101RenderedRestrictionWords.datum,
      IU4101PhysicalPacketRoster.packet,hi_cp] using nr.symm
  have sem : SemanticWord s.P s.B s.C s.E d r (main a) (single u) := by
    rw [h1]
    refine ⟨len.symm,?_⟩
    intro l lh
    have q := fs.2 l.v (show l < lo (single u) from len.symm ▸ lh)
    rw [wd,(word_at_spec _ _ _ _ _ _ _).2 l.v lh,asN_v] at q
    exact q
  have o := occurs_semantic s sem (occurs_single s u)
  refine ⟨f j,?_⟩
  have nz : ¬ IU4102.void (rank s.P.I r) := fun z => z _ (IU4103.succMem pre)
  have nl : ¬ IU4102.lim (rank s.P.I r) := fun z => z.2 ⟨i,pre⟩
  dsimp only [term,bookOf,IU4101CanonicalRawPoint.lowerView]
  rw [ite_eq_right nz,ite_eq_right nl,ej,hi_cp,word_vary]
  change Occurs s d r (physicalWord s.P a) _
  rw [physicalWord,h2,word_prefix_zero,initialWord]
  split
  · exact o
  · exact occurs_append s o

end IU4101Lock
