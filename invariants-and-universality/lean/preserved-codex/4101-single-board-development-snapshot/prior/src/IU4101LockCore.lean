import IU4101LockCertified
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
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

variable (s : Setting M) (h : Batch M) {D₀ d : M.obj}

def Unfilled :=
  ∃ d, M.mem d s.P.X ∧ ∃ j : N M, ∃ (y : M.obj) (c : N M), IU4102.row s.R c.v y ∧
    GuardHit (contextOf s h) j c ∧ Gap s.P s.L s.W (read M h.F d) y (window s.P c)

theorem physical_or_gap (a : Actual s h D₀) : PhysicalStep (contextOf s h) ∨ Unfilled s h := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no d hd i w sh
  have hx := (IU4103.typed a.graph (legal_read_old a.graph hd)).2
  by_cases core : CoreTime i
  · obtain ⟨V,act,com⟩ := actual_temporary_completion s.trees sh
    obtain ⟨v,av⟩ := filler s
    obtain ⟨w',p,lt,g,_,_⟩ := cover_target s act sh com av
    obtain ⟨y,c,t,yc,hit,q,cl,locks⟩ := installed s h a hd g (hi i)
    have hy := ((s.basis.rows c y).mp yc).1
    have ok : ¬ Gap s.P s.L s.W (read M h.F d) y (window s.P c) :=
      fun f => no ⟨d,hd,hi i,y,c,yc,hit,f⟩
    obtain ⟨u,e,st,seen⟩ := complete_roster s hy ⟨cl,locks⟩ ok c
    have order : OrderedGuard s.P s.L s.W s.R u c (scheduled s.P s.L s.W y c) := ⟨⟨y,yc,rfl⟩,seen⟩
    have cert := certified s.trees s.basis yc st hx seen
    exact ⟨u,c,_,0,structural_prefix_trans p (structural_prefix_trans q e),tll lt (ll q.1 e.1),
      st.1,fun _ => ⟨hit,order,cert⟩,fun f => (f.1 core.1).elim,
      fun b => (b.1 core.1).elim,fun r => (r.2 core.2).elim⟩
  · exact off_core s h hx i core sh

theorem local_or_gap (a : Actual s h D₀) :
    Local (contextOf s h) ∨ Unfilled s h ∨ Unsettled (contextOf s h) := by
  rcases physical_or_gap s h a with step|gap
  · by_cases bad : Unsettled (contextOf s h)
    · exact .inr (.inr bad)
    exact .inl (local_of_leaves _ s.basis a.graph (control_of_numerical _ s.basis a.graph bad) step)
  · exact .inr (.inl gap)

end IU4101Lock
