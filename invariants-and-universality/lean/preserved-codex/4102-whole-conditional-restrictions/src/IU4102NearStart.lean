import IU4102JointCut
import IU4102SplitService
import IU4102HiddenKeySigns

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

open IU4101RecordKeyFilter IU4101DualSuccessorPlacement
variable {H : M.obj} {low up downBits upBits : N M}

open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101GuardBeforeCore IU4101FrozenCoreTrial
open IU4101PathPrefixTransport IU4101FreezeRoster IU4101PathGuardCore
variable {u c : N M}

theorem keepNearSigned (s : Setting M)
    (num : PairNumbering M.omega I z o) (bank : ColumnBank M.omega s.P.a I z o e N₀)
    (chart : PhysicalChart M.omega s.P.a I z o N₀ s.P.X p)
    (j : N M) (hv : M.mem Y₀ s.P.X) (guard : IU4102.row s.R j.v Y₀) :
    ∃ l : N M, ∀ b : N M, l ≤ b → ∀ Y, M.mem Y s.P.X →
      Near M.omega I z o N₀ b.v Y₀ Y → IU4102.row s.R j.v Y := by
  let P := s.P
  have obs : RawObservations M.omega P.a P.X P.O P.J P.S P.z P.u P.v P.t :=
    ⟨P.places,P.old,P.old_rows⟩
  have single := fun (i : M.obj) (iw : M.mem i M.omega) =>
    obs.singleControlled (j:=i) P.H P.hw num bank chart iw
  obtain ⟨k,kw,ok⟩ := signedNear P s.basis single j.v j.ok
  let l : N M := ⟨k,kw⟩
  refine ⟨l,?_⟩
  intro b lb Y hy near
  apply (ok _ _ hv hy ?_).mp guard
  intro q i m n r t qk
  let a : N M := ⟨q,IU311Internal.bounded_nat l q qk⟩
  exact near _ _ _ _ _ _ (tll (show a < l from qk) lb)

theorem bottomPinned (s : Setting M) {b : N M} (hv : M.mem Y₀ s.P.X) (hy : M.mem Y s.P.X)
    (wb : S w ≤ b) (pin : Pins s b Y₀ Y) (l : N M)
    (used : TargetUsed w (cp (rankIndex s.P s.z) l)) :
    read M (read M Y s.z) l.v = read M (read M Y₀ s.z) l.v := by
  have lb := tll (ltS.mpr (marked_le (s:=s) (i:=s.z) used)) wb
  have old := (s.P.raw _).mp hv
  have curr := (s.P.raw _).mp hy
  have roster := legal_read_old old.family s.za
  obtain ⟨f,r,h⟩ := (pin l.v _ lb).mpr ⟨_,roster,legal_read_old (old.roster roster) l.ok⟩
  rw [read_old curr.family r,read_old (curr.roster r) h]

theorem pathsNearSlots (sh : Shape s w) (hv : M.mem Y₀ s.P.X) (hy : M.mem Y s.P.X)
    (paths : ∀ i j : N M, i < lo (chosen s.P w) → j < S c →
      read M (rawPath (rank s.P.I (ranked (ranks s.P w) i)) Y (hi (hi (pairAt s.P w i)))) j.v =
      read M (rawPath (rank s.P.I (ranked (ranks s.P w) i)) Y₀ (hi (hi (pairAt s.P w i)))) j.v)
    (r l d : N M) (used : TargetUsed w (cp r l)) (li : IU4102.lim (rank s.P.I r)) (dc : d < S c) :
    slot s.P s.L s.W r (rawPath (rank s.P.I r) Y₀ l) d =
      slot s.P s.L s.W r (rawPath (rank s.P.I r) Y l) d := by
  obtain ⟨a,hit⟩ := used
  have eq : lo a = r := (sh.1.2.1 _ _ hit).trans (lo_cp _ _)
  have ar : active s.P r := eq ▸ sh.2.2 _ _ hit
  obtain ⟨i,iw,ia⟩ := hit
  have good : limitMatch s.P w i := by rwa [limitMatch,ia,lo_cp,eq]
  obtain ⟨j,hj,read'⟩ := (member_positions (limit_match_code s.P (Num.const w)) (lo w) i).mpr ⟨iw,good⟩
  have entry : pairAt s.P w j = cp a (cp r l) := (congrArg (look w) read').trans ia
  apply (slot_iff_prefix_digits s.trees ar li (raw_limit_maps hv ar li l)
    (raw_limit_maps hy ar li l) d).mpr
  intro m md
  have same := paths j m hj (llt md dc)
  rw [rank_reads s.P w hj,entry,lo_cp,eq,hi_cp,hi_cp] at same
  exact same.symm

/-- The incidence guard is formed from the already enlarged word u,
while the limit and bottom locks refer to the pre-freeze word w. -/
theorem nearStart (F : Layout s) (h : Batch M) (act : Actual s h D₀)
    (real' : X = prepared (bookOf s h) d₀)
    (num : PairNumbering M.omega I z o) (bank : ColumnBank M.omega s.P.a I z o e N₀)
    (chart : PhysicalChart M.omega s.P.a I z o N₀ s.P.X p)
    (move : Move s R X Y₀) (sh : Shape s w) (hw : Holds s R w)
    (cut : CutSide F X Y₀ w c) (su : Shape s u) (hu : Holds s R u) :
    ∃ l : N M, ∀ b : N M, l ≤ b → ∀ Y, M.mem Y s.P.X →
      Near M.omega I z o N₀ b.v Y₀ Y → Pins s b Y₀ Y →
      Incidence s.P X Y u ∧
      (∀ l : N M, TargetUsed w (cp (rankIndex s.P s.z) l) →
        read M (read M Y s.z) l.v = read M (read M Y₀ s.z) l.v) ∧
      (∀ r l d, TargetUsed w (cp r l) → IU4102.lim (rank s.P.I r) → d < S c →
        slot s.P s.L s.W r (rawPath (rank s.P.I r) Y₀ l) d =
          slot s.P s.L s.W r (rawPath (rank s.P.I r) Y l) d) ∧
      Roster s.P s.L s.W (rankRows s.P w) (Out s.P X w false) (Out s.P Y w true)
        (early s X Y₀ w (S c)) (S c) (len s.P w) := by
  subst X
  have hx := (s.P.raw _).mpr move.source
  have hv := (s.P.raw _).mpr move.target
  obtain ⟨guard,gv,evaluate⟩ :=
    pre_guard s.basis hv (bits s.P u) (targets s.P w (S c)) (target_ranks sh)
  obtain ⟨l,stay⟩ := keepNearSigned s num bank chart guard hv gv
  refine ⟨plus l (S w),?_⟩
  intro b lb Y hy near pin
  obtain ⟨test,path⟩ := evaluate Y (stay b (ll (leP _ _) lb) Y hy near)
  have paths (i j : N M) (hi' : i < lo (chosen s.P w)) (hj : j < S c) :
      read M (rawPath (rank s.P.I (ranked (ranks s.P w) i)) Y (hi (hi (pairAt s.P w i)))) j.v =
      read M (rawPath (rank s.P.I (ranked (ranks s.P w) i)) Y₀ (hi (hi (pairAt s.P w i)))) j.v := by
    have lt : i < lo (targets s.P w (S c)) :=
      (show lo (targets s.P w (S c)) = lo (chosen s.P w) from lo_tab _ _).symm ▸ hi'
    have read' := path i j lt
    rw [target_read s.P w (S c) hi',pathTarget,hi_cp,hi_cp,lo_cp,lo_cp] at read'
    rw [rank_reads s.P w hi']
    exact read' hj
  have rows := actual_old_paths move.per sh hw hx hv move.acts
  have safe := (cut.raise (le_of_lt (next c))).safe
  refine ⟨locked move.per su hu hx hv hy move.acts test,bottomPinned s hv hy (ll (leQ _ _) lb) pin,
    pathsNearSlots sh hv hy paths,?_⟩
  exact projected_roster s.trees move.per sh rows hy safe
    (fun x flag ok i j ih jh => cut.sep x flag ok i j c ih jh (IU823FO.refl _))
    (canonical_rows_separate act.raw h.table s.trees s.zero s.allocation sh) paths

#print axioms keepNearSigned
#print axioms bottomPinned
#print axioms pathsNearSlots
#print axioms nearStart
end IU4102Physical
