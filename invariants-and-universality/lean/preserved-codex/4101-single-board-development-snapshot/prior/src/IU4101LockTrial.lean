import IU4101LockDepth
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101CanonicalBottomMatches IU4101OriginalBottomPins IU4101GuardBeforeCore
open IU4101FrozenCoreTrial IU4101RectangleGuard IU4101PathGuardCore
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

theorem source_read (a : Actual s h D₀) (hd : M.mem d s.P.X) :
    read M h.F d = output s.P (Aligned h.p) s.L s.W s.T s.B s.C s.E d h.table :=
  ((a.reads d _).mp (legal_read_old a.graph hd)).2

/-- Choose the incidence word only AFTER the freeze, so it also tests
every early rung incident with an old vertex. The pinned section is
then refined once. Its window determines the length of the actual
continuations we match. -/
theorem installed (a : Actual s h D₀) (hd : M.mem d s.P.X)
    (old : ClosedShape s.P s.L s.W w) (stage : N M) :
    ∃ (y : M.obj) (c t : N M), IU4102.row s.R c.v y ∧ GuardHit (contextOf s h) stage c ∧
      Pre w t ∧ ClosedShape s.P s.L s.W t ∧
      Locks s.P s.L s.W (read M h.F d) y t (window s.P c) := by
  rw [source_read s h a hd]
  let x := output s.P (Aligned h.p) s.L s.W s.T s.B s.C s.E d h.table
  have hx : M.mem x s.P.X := output_in_model a.raw _ s.trees s.zero s.allocation
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := s.diagram
  obtain ⟨V,act,com⟩ := actual_temporary_completion s.trees old
  obtain ⟨v,hv,mv⟩ := moved s act hx
  have rows := actual_old_paths act old com hx hv mv
  obtain ⟨k,_,avoid,sepX,sepY⟩ := actual_common_cutoff diagram s.trees old rows 0
  let u := early s x v w (S k)
  obtain ⟨pre,cl,done⟩ := actual_closed_freeze_extension s.trees act old com rows (S k)
  have safe : Clear s w (S k) :=
    fun i j l ih jh kl => avoid i j l ih jh (ll (le_of_lt (next k)) kl)
  obtain ⟨guard,gv,evaluate⟩ :=
    pre_guard s.basis hv (bits s.P u) (targets s.P w (S k)) (target_ranks old)
  obtain ⟨b,gb,e,br⟩ := original_board s.chart s.za s.zero hv
  obtain ⟨sm,sub,nz,array,values,inj,marks⟩ :=
    actual_bottom_pins a.raw h.table s.trees s.zero s.allocation s.za hx hv act mv gb.1 br old com
  obtain ⟨Y,_,fixed,c,yc,into⟩ :=
    next_pinned_signed_guard s.P s.basis s.za s.zero s.chart s.dense a.bank a.sections
      sm sub nz array values inj gb marks guard stage (e.symm ▸ gv)
  let y := physicalBoard s.P.a s.z s.c Y
  have hy : M.mem y s.P.X := ((s.basis.rows c y).mp yc).1
  obtain ⟨test,path⟩ := evaluate y (into y yc).1
  have inc : Incidence s.P x y u := locked act cl done hx hv hy mv test
  have bottom (l : N M) (m : TargetUsed w (cp (rankIndex s.P s.z) l)) :
      read M (read M y s.z) l.v = read M (read M v s.z) l.v := by
    have p := (mark_exact s.P s.z w _).mpr ⟨l,rfl,m⟩
    have val := (fixed (S l).v p).trans (marks _ p).symm
    unfold y physicalBoard
    rw [patch_read_same s.za,← br,read_old (bottom_roster_actual Y).1 ((bottom_roster_actual Y).2 l),
      read_old (bottom_roster_actual b).1 ((bottom_roster_actual b).2 l),bottomDatum,bottomDatum,val]
  have paths (i j : N M) (hi' : i < lo (chosen s.P w)) (hj : j < S k) :
      read M (rawPath (rank s.P.I (ranked (ranks s.P w) i)) y (hi (hi (pairAt s.P w i)))) j.v =
      read M (rawPath (rank s.P.I (ranked (ranks s.P w) i)) v (hi (hi (pairAt s.P w i)))) j.v := by
    have l : i < lo (targets s.P w (S k)) :=
      (show lo (targets s.P w (S k)) = lo (chosen s.P w) from lo_tab _ _).symm ▸ hi'
    have g := path i j l
    rw [target_read s.P w (S k) hi',pathTarget,hi_cp,hi_cp,lo_cp,lo_cp] at g
    rw [rank_reads s.P w hi']
    exact g hj
  have sep (z : M.obj) (flag : Bool) : (z = x ∧ flag = false) ∨ (z = v ∧ flag = true) →
      ∀ j l : N M, j < lo (chosen s.P w) → l < lo (chosen s.P w) →
      ranked (ranks s.P w) j = ranked (ranks s.P w) l →
      read M (traces s.P z w flag) j.v ≠ read M (traces s.P z w flag) l.v →
      slot s.P s.L s.W (ranked (ranks s.P w) j) (read M (traces s.P z w flag) j.v) k ≠
        slot s.P s.L s.W (ranked (ranks s.P w) l) (read M (traces s.P z w flag) l.v) k := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) i j h₁ h₂
    · exact sepX i j k h₁ h₂ (IU823FO.refl _)
    · exact sepY i j k h₁ h₂ (IU823FO.refl _)
  have ready := projected_roster s.trees act old rows hy safe sep
    (canonical_rows_separate a.raw h.table s.trees s.zero s.allocation old) paths
  let n := window s.P c
  let z := constantLength n
  let t := long s x v y z w (S k)
  have ut : Pre u t := run_extends_word _ _ _ _ _ _ _ _ _ _
  have shp := (actual_continuation_roster (Z:=z) s.trees act cl done ready).1
  exact ⟨y,c,t,yc,fun _ f => (into _ f).2,structural_prefix_trans pre ut,shp,
    long_locks s n hx hv hy act mv old com safe ready bottom inc⟩

end IU4101Lock
