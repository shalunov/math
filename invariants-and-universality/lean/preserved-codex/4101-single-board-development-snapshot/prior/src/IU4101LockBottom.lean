import IU4101LockEndpoint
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

/-- The given batch supplies precisely the located aligned payloads,
so this uses neither a second table nor an assumed pre-alignment raw
bank. The observed cylinder is that of the actual target vertex. -/
theorem bottom (a : Actual s h D₀) (hd : M.mem d s.P.X) (hy : M.mem y s.P.X)
    (sh : ClosedShape s.P s.L s.W w) (ar : active s.P r) (zr : IU4102.void (rank s.P.I r))
    (ba : M.mem b s.P.a) (post : IU4102.succ (rank s.P.I r) b) (high : ¬ HighTwin s d b w)
    (n l : N M) : ∃ k, FitsAt s.P s.L s.W (read M h.F d) y n w r k l := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  obtain ⟨board,gb,_,br⟩ := original_board s.chart (active_mem ar) zr hy
  let z := rank s.P.I r
  let real : Real M := ⟨read M board (S l).v,(M.power_spec _ _).mp (gb.1.2 _ (S l).ok)⟩
  let U := testWord s.P s.T s.B s.C s.E d r (rankIndex s.P b) (highs s d b w)
  let names := namesWord s.P r U
  let V := IU4101BottomRecords.wordAt z d names
  let cap := bottomCap (Aligned h.p) z d w
  have pb := actual_plane s ba post
  obtain ⟨m,part,big,obs⟩ := actual_upper_only diagram s.tower s.trees.ladders s.trees.height hd
    ar (rank_index_actual ba).2 (by rwa [(rank_index_actual ba).1]) (by rwa [(rank_index_actual ba).1])
    a.lookup (lo U) U (highs s d b w) (ubits s y b w l) (IU4101Dictionary.node real n) cap
    (fun j jh => (high_fields s ar ba post j jh).1) (fun j jh => (high_fields s ar ba post j jh).2)
    (fun _ => older_snoc (defaultName r)) (high_separate s high)
  have len : lo names = lo U := lo_tab _ _
  have word : Word (lo U) V := len ▸ (IU4101BottomRecords.word_at_is_word z d names).1
  have named : ∀ j, M.mem j (lo U).v → IU4101BottomRecords.letters z d (read M V j) := by
    intro j jh
    exact ⟨_,(IU4101BottomRecords.word_at_is_word z d names).2 j (len.symm ▸ jh)⟩
  obtain ⟨k,val,fresh⟩ := fresh_value_slot (r:=r) a.raw word named big
  have physical : IU311Internal.Near M n real.v (payload (Aligned h.p) m (lo U) V) := by
    have p := a.located m _ ((IU311Internal.real_iff _ _).mpr ⟨wordName (lo U) V,rfl⟩)
    have length : lo (IU4101Dictionary.node real n) = n := lo_tab _ _
    rw [part,length] at p
    exact fun j jh => (near_of_same_word (real_fits_node real n) (real_fits_word _) j
      (length.symm ▸ jh)).trans (p j jh)
  have cb := canonical_board_exact (z:=z) (D:=d) a.raw
  have near : IU311Internal.Near M n (read M board (S l).v)
      (read M (canonicalBoard (Aligned h.p) z d) (S k).v) := by
    rw [cb.2,val]
    exact physical
  have alloc : ∀ i n j, IU4102.rel s.L i n j → TripleRank M.omega s.P.a (rank s.P.I r) j := by
    rw [IU4103.emptyEq s.P.H zr s.zero]; exact s.allocation
  have ready : Vertex s.P s.L s.W (read M h.F d) y n w r k l := by
    refine ⟨fresh,?_,fun li => (li.1 zr).elim⟩
    intro _ j jn v
    have hx := (IU4103.typed a.graph (legal_read_old a.graph hd)).2
    rw [digit_read hx (active_mem ar) zr,digit_read hy (active_mem ar) zr,source_read s h a hd,
      bottom_read a.raw h.table s.trees zr alloc (active_mem ar),← br,
      read_old (bottom_roster_actual board).1 ((bottom_roster_actual board).2 l)]
    exact payload_digit cb.1 gb.1 near j jn v
  have view := actual_zero_view (U:=U) s h a hd ar zr val
  exact ⟨k,endpoint s h a hd sh ar (fun ⟨_,e⟩ => zr _ (IU4103.succMem e)) ba post ready obs view.1 view.2⟩

end IU4101Lock
