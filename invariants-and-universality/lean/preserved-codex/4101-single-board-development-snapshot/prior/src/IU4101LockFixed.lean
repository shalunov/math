import IU4101LockPhysical
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101CanonicalLimitRoster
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

variable {r k l n j : N M} (s : Setting M) (h : Batch M) {D₀ d v : M.obj}

def Fixes (P : RawPlan M) (U : M.obj) (p : N M) :=
  IU4102.rel U (rank P.I (lo p)) (hi p).v (hi p).v

theorem fixed_read (a : Actual s h D₀) (loc : Local (contextOf s h))
    (hd : M.mem d s.P.X) (ap : active s.P (lo p)) (aq : active s.P (lo q))
    (ak : active s.P (lo k)) (j : N M) :
    ∃ U b, TreeAction M.omega s.P.a s.L s.W U ∧ Fixes s.P U p ∧ Fixes s.P U q ∧ Fixes s.P U k ∧
      Near (contextOf s h) d (fun x => ∃ y, M.mem y s.P.X ∧
        MovedDiagram M.omega s.P.a s.L s.W U x y ∧ (IU4102.row s.P.O j.v y ↔ (b : N M) = 0)) := by
  obtain ⟨V,act,eq⟩ := identityAction s.P.H M.omega s.P.a s.L s.W
  have sh := initial_closed (contextOf s h)
  have done : Completes s.P.a s.P.I V (lo (initial M)) := by
    rintro _ _ ⟨i,ih,_⟩
    simp only [initial,IU4101Fusion.frame,lo_cp,lo_tab] at ih
    exact (lt0 _ ih).elim
  obtain ⟨w₁,_,_,s₁,c₁,m₁⟩ := cover_target s act sh done ap
  obtain ⟨w₂,r₂,_,s₂,c₂,m₂⟩ := cover_target s act s₁ c₁ aq
  obtain ⟨w₃,r₃,_,s₃,c₃,m₃⟩ := cover_target s act s₂ c₂ ak
  obtain ⟨t,⟨pre,_,cl,_,_,_,test⟩,seen⟩ := loc d hd (readAt j) w₃ s₃
  obtain ⟨U,u,com⟩ := actual_temporary_completion s.trees cl
  have fixed (z : N M) (az : active s.P (lo z)) (mz : TargetUsed w₃ z) : Fixes s.P U z := by
    obtain ⟨b,m⟩ := mz
    have ab : lo b = lo z := s₃.1.2.1 _ _ m
    have r := c₃ _ _ m _ (active_mem az) (by rwa [ab])
    have t := completes_mono pre com _ _ m _ (active_mem az) (by rwa [ab])
    rw [eq _ _ _ r] at t
    exact t
  refine ⟨U,signBit t,u,fixed p ap (use_mono r₃ (use_mono r₂ m₁)),fixed q aq (use_mono r₃ m₂),
    fixed k ak m₃,observation t,seen,?_⟩
  intro z hz obs
  have hx := (IU4103.typed a.graph (legal_read_old a.graph hz)).2
  obtain ⟨y,hy,mv⟩ := moved s u hx
  have pin := (test z hz obs _ (legal_read_old a.graph hz)).2 (by
    simp only [ReadTime,readAt,lo_cp,hi_cp,IU823FO.nz,ne_eq,not_false_eq_true,and_self])
  rw [readAt,hi_cp] at pin
  exact ⟨y,hy,mv,agrees_sound s.trees u hx hy com mv pin⟩

theorem leaf_iff {x : M.obj} (hx : M.mem x s.P.X) (ar : active s.P r) (k n m : N M) :
    IU4102.row s.P.O (readLeaf s.P (cp r (cp k (cp n m)))).v x ↔
      RawTest x (rank s.P.I r) k.v n.v m.v := by
  let u := cp r (cp k (cp n m))
  have ix : IU4102.val s.P.I (rank s.P.I r) (lo u).v := by rw [show lo u = r from lo_cp _ _]; exact ar
  simpa only [u,lo_cp,hi_cp] using
    ((s.basis.single (readLeaf s.P u) x).1.symm.trans (physical_leaf s.P s.basis ix hx))

theorem known_read (a : Actual s h D₀) (loc : Local (contextOf s h)) (hd : M.mem d s.P.X)
    (ar : active s.P r) (ap : active s.P (lo p)) (aq : active s.P (lo q)) (k n m : N M) :
    ∃ U b, TreeAction M.omega s.P.a s.L s.W U ∧ IU4102.rel U (rank s.P.I r) k.v k.v ∧
      Fixes s.P U p ∧ Fixes s.P U q ∧ Near (contextOf s h) d (fun x => ∃ y, M.mem y s.P.X ∧
        MovedDiagram M.omega s.P.a s.L s.W U x y ∧ (RawTest y (rank s.P.I r) k.v n.v m.v ↔ (b : N M) = 0)) := by
  obtain ⟨U,b,act,z,x,y,u,obs,run⟩ := fixed_read s h a loc hd
    (p:=cp r k) (by rw [lo_cp]; exact ar) ap aq (readLeaf s.P (cp r (cp k (cp n m))))
  simp only [Fixes,lo_cp,hi_cp] at z
  refine ⟨U,b,act,z,x,y,u,obs,?_⟩
  intro t ht see
  obtain ⟨j,jx,mv,test⟩ := run t ht see
  exact ⟨j,jx,mv,(leaf_iff s jx ar k n m).symm.trans test⟩

end IU4101Lock
