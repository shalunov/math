import IU4101LockAlong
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

def Stop (s : Setting M) (d t z : M.obj) :=
  ∀ x, IU4102.le x z → SameAt s d t (rankIndex s.P x)

theorem at_stop (v : M.obj) (below : Below (bookOf s h) d t v)
    (eq : alphabet (bookOf s h) d v = alphabet (bookOf s h) t v) : Stop s d t v := by
  intro x le
  rcases le with smaller|rfl
  · exact below _ smaller
  · exact eq

theorem stop_hop (upto : Stop s d t z) (oz : IU4102.ord z)
    (ar : active s.P r) (rel : IU4102.le (rank s.P.I r) z)
    {val : M.obj} (pre : IU4102.succ val (rank s.P.I r)) :
    Hop s d t r := by
  have be := before_eq_index s.trees.height (active_mem ar) pre
  have now := upto _ rel
  rw [rank_index_read ar] at now be
  exact ⟨by rw [be]; exact upto _ (.inl (IU4103.subOfLe oz rel _ (IU4103.succMem pre))),now⟩

theorem rung_hop (upto : Stop s d t z) (oz : IU4102.ord z)
    (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (rel : IU4102.le (rank s.P.I (rungIndex s.P s.L r j)) z) :
    Hop s d t (rungIndex s.P s.L r j) :=
  stop_hop s upto oz (rung_info s ar li j).1 rel
    (rung_predecessor s.trees s.zero s.allocation ar li j).2

theorem number_at {v : M.obj} (ua : M.mem z s.P.a) (rel : IU4102.rel s.L z j.v v)
    (gf : IU4103.maps f (S j).v M.omega) : ∃ l, slotWord s.W v l = f := by
  obtain ⟨b,hb,gb,_,one⟩ := s.trees.words.slots z j.v v (S j).v ua rel (original_succ j)
  obtain ⟨k,gk⟩ := IU4103.total gb gf
  let l := (⟨k,(IU4103.typed gb gk).2⟩ : N M)
  have n := (slot_word_read s.trees ua rel l).2
  rw [word_bank_read s.trees.words hb] at n
  exact ⟨l,one _ _ _ n gk⟩

theorem addressed_transfer (ua : M.mem z s.P.a) {v : M.obj} (va : M.mem v s.P.a)
    (rel : IU4102.rel s.L z j.v v) (upto : Stop s d t v) (k : N M) :
    ∃ l, Display s.P s.B s.C s.E d t (rankIndex s.P v)
      (allPacket s.P s.L s.W s.B s.C s.E d v k)
      (allPacket s.P s.L s.W s.B s.C s.E t v l) := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  obtain ⟨e,ar⟩ := rank_index_actual (P:=s.P) ua
  have li : IU4102.lim (rank s.P.I (rankIndex s.P z)) := by
    rw [e]; exact (IU4103.typed s.trees.ladders.1 rel.choose_spec.1).1.2
  have rung := exact_rung_index (P:=s.P) s.trees ua rel
  have hops (m : N M) (mh : m < S j) : Hop s d t (rungIndex s.P s.L (rankIndex s.P z) m) := by
    have lo := IU4101LimitMessages.rung_mono s.trees.height s.trees.ladders diagram ar li (ltS.mp mh)
    rw [rung,(rank_index_actual va).1] at lo
    exact rung_hop s upto (IU4101.leOrd s.trees.height (.inl va)) ar li lo
  obtain ⟨mp,rd⟩ := conversion s d t (slotWord s.W v k) (rankIndex s.P z) (S j)
  obtain ⟨l,el⟩ := number_at s ua rel mp
  have paired := along_display s ar li hops rd (next j)
  rw [rung] at paired
  refine ⟨l,?_⟩
  rw [all_packet_addressed s.trees ua rel,all_packet_addressed s.trees ua rel,el]
  exact paired

theorem packet_transfer (ar : active s.P r) (pr : IU4102.succ z (rank s.P.I r))
    (upto : Stop s d t (rank s.P.I r)) (k : N M) :
    ∃ l, Display s.P s.B s.C s.E d t r
      (allPacket s.P s.L s.W s.B s.C s.E d (rank s.P.I r) k)
      (allPacket s.P s.L s.W s.B s.C s.E t (rank s.P.I r) l) := by
  by_cases free : unaddressed s.P.a s.L (rank s.P.I r)
  · have hop := stop_hop s upto (IU4101.leOrd s.trees.height (.inl (active_mem ar))) ar (.inr rfl) pr
    let l := twin s d t r k
    refine ⟨l,?_⟩
    rw [all_packet_free free,all_packet_free free,rank_index_read ar]
    obtain ⟨a₁,a₂,pa,fa,_⟩ := packet_at_fields s.P s.B s.C s.E d r k (noParent M)
    obtain ⟨b₁,b₂,pb,fb,_⟩ := packet_at_fields s.P s.B s.C s.E t r l (noParent M)
    have prec := before_rank_actual ar s.trees.height pr
    have eq := fa.trans ((twin_exact s hop k).trans fb.symm)
    have pi := display (a₁.trans b₁.symm) (a₂.trans b₂.symm)
      (by rw [a₁]; exact prec.2) (by rw [a₂]; exact ar)
      (by rw [a₁,a₂]; exact .inl (prec.1.symm ▸ pr)) (no_parent pa pb) eq
    rwa [a₂] at pi
  unfold unaddressed at free
  obtain ⟨u,m,ua,rel⟩ := Classical.byContradiction free
  have lim := (IU4103.typed s.trees.ladders.1 rel.choose_spec.1).1.2
  have mw := (s.trees.spaced.omegaSlots u ua lim m).mp ⟨_,rel⟩
  have H := addressed_transfer s ua (active_mem ar) (j:=⟨m,mw⟩) rel upto k
  rwa [rank_index_read ar] at H

end IU4101Lock
