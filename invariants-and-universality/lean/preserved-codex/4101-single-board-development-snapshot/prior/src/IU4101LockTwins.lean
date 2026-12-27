import IU4101LockNeighbors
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

variable {n r k l : N M} (s : Setting M) (h : Batch M) {D₀ d i b : M.obj}

theorem slots_used {j : N M} (a : j < lo (slots w r)) :
    SourceUsed w (cp r (look (slots w r) j)) :=
  ((member_positions (has_slot_code w r) _ _).mp ⟨j,a,rfl⟩).2

def LowTwin (d i : M.obj) (w : N M) :=
  ∃ k l : N M, k ≠ l ∧ SourceUsed w (cp (rankIndex s.P i) k) ∧ SourceUsed w (cp (rankIndex s.P i) l) ∧
    lo (term (bookOf s h) d i k) = lo (term (bookOf s h) d i l) ∧
    ∀ j : N M, j < width (bookOf s h) d i k → j < width (bookOf s h) d i l →
      letter (bookOf s h) d i k j = letter (bookOf s h) d i l j

def HighTwin (d b : M.obj) (w : N M) :=
  ∃ k l : N M, k ≠ l ∧ SourceUsed w (cp (rankIndex s.P b) k) ∧ SourceUsed w (cp (rankIndex s.P b) l) ∧
    SemanticRecord s.P s.B s.C s.E d (allPacket s.P s.L s.W s.B s.C s.E d b k)
      (allPacket s.P s.L s.W s.B s.C s.E d b l)

theorem low_separate (ok : ¬ LowTwin s h d i w) :
    let dl := lowerViews s.P (Aligned h.p) s.L s.W s.B s.C s.E d i (slots w (rankIndex s.P i))
    ∀ j k : N M, j < lo dl → k < lo dl → j ≠ k →
      IU4101LowerFamilyPlacement.lab dl j = IU4101LowerFamilyPlacement.lab dl k →
      ∃ o : N M, o < lo (hi (look dl j)) ∧ o < lo (hi (look dl k)) ∧
        symbolAt s.P s.B s.C s.E d (rankIndex s.P i) (look (hi (look dl j)) o) ≠
          symbolAt s.P s.B s.C s.E d (rankIndex s.P i) (look (hi (look dl k)) o) := by
  intro dl j k jh kh ne eq
  have len : lo dl = lo (slots w (rankIndex s.P i)) := lo_tab _ _
  rw [len] at jh kh
  unfold IU4101LowerFamilyPlacement.lab at eq
  dsimp only [dl] at eq ⊢
  rw [lower_views_read _ _ _ _ _ _ _ _ _ _ jh,lower_views_read _ _ _ _ _ _ _ _ _ _ kh] at eq ⊢
  apply Classical.byContradiction
  intro fail
  exact ok ⟨_,_,slots_distinct jh kh ne,slots_used jh,slots_used kh,eq,
    fun o a b => Classical.byContradiction fun f => fail ⟨o,a,b,f⟩⟩

theorem high_separate (ok : ¬ HighTwin s d b w) :
    let ul := upperPackets s.P s.L s.W s.B s.C s.E d b (slots w (rankIndex s.P b))
    ∀ j k : N M, j < lo ul → k < lo ul → j ≠ k →
      ¬ SemanticRecord s.P s.B s.C s.E d (look ul j) (look ul k) := by
  intro ul j k jh kh ne eq
  have len : lo ul = lo (slots w (rankIndex s.P b)) := lo_tab _ _
  rw [len] at jh kh
  dsimp only [ul] at eq
  rw [upper_packets_read _ _ _ _ _ _ _ _ _ jh,upper_packets_read _ _ _ _ _ _ _ _ _ kh] at eq
  exact ok ⟨_,_,slots_distinct jh kh ne,slots_used jh,slots_used kh,eq⟩

theorem actual_plane (ba : M.mem b s.P.a) (ib : IU4102.succ i b) :
    IU4102.val s.T b (plane s.P s.T (rankIndex s.P b)) := by
  obtain ⟨_,_,_,_,_,_,_,g⟩ := s.diagram
  rw [plane,(rank_index_actual ba).1]
  exact legal_read_old g.layout.parents ⟨ba,i,ib⟩

theorem same_successor {a b c : M.obj} (h : IU4102.succ a b) (g : IU4102.succ a c) : b = c :=
  M.ext _ _ fun t => (h t).trans (g t).symm

end IU4101Lock
