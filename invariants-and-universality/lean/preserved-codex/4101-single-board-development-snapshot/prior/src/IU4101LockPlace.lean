import IU4101LockSweep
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


variable {n r k l : N M}

/-- The concrete tests on a new source vertex. Each sign is the
one already present at the target, on both incident ranks. -/
structure FitsAt (P : RawPlan M) (L W x y : M.obj) (n w r k l : N M) : Prop where
  fresh : ¬ SourceUsed w (cp r k)
  down : ∀ i j : N M, Meets w i j → IU4102.succ (rank P.I (lo i)) (rank P.I r) →
    (RawTest x (rank P.I r) k.v (hi i).v (0 : N M).v ↔
      RawTest y (rank P.I r) l.v (hi j).v (0 : N M).v)
  up : ∀ i j : N M, Meets w i j → IU4102.succ (rank P.I r) (rank P.I (lo i)) →
    (RawTest x (rank P.I (lo i)) (hi i).v k.v (0 : N M).v ↔
      RawTest y (rank P.I (lo i)) (hi j).v l.v (0 : N M).v)
  bottom : IU4102.void (rank P.I r) → ∀ d : N M, d < n → ∀ m,
    RawTest x (rank P.I r) k.v d.v m ↔ RawTest y (rank P.I r) l.v d.v m
  path : IU4102.lim (rank P.I r) → ∀ d : N M, d < n →
    Meets w (slot P L W r (rawPath (rank P.I r) x k) d) (slot P L W r (rawPath (rank P.I r) y l) d)

theorem no_loop (i : M.obj) : ¬ IU4102.succ i i := by
  intro h
  have mem : M.mem i (M.pair i i) := (M.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨b,a,m⟩ := M.foundation (M.pair i i) (fun e => M.empty_spec _ (e ▸ mem))
  have e := ((M.pair_spec _ _ _).mp a).elim id id
  subst b
  exact m i (IU4103.succMem h) mem

theorem edges_append (locks : Incidence P x y w) (new : FitsAt P L W x y n w r k l) :
    Incidence P x y (appendPair w (cp r k) (cp r l)) := by
  intro i j a b ij ab succ
  rcases (meets_append _ _ _ _ _).mp ij with p|⟨rfl,rfl⟩ <;>
    rcases (meets_append _ _ _ _ _).mp ab with q|⟨rfl,rfl⟩
  · exact locks _ _ _ _ p q succ
  · rw [lo_cp] at succ
    simpa only [lo_cp,hi_cp] using new.down i j p succ
  · rw [lo_cp] at succ
    simpa only [lo_cp,hi_cp] using new.up a b q succ
  · exact (no_loop _ succ).elim

theorem pair_split {a b c d : N M} (e : cp a b = cp c d) : a = c ∧ b = d :=
  ⟨by simpa only [lo_cp] using congrArg lo e,by simpa only [hi_cp] using congrArg hi e⟩

theorem append_locks (locks : Locks P L W x y w n) (new : FitsAt P L W x y n w r k l) :
    Locks P L W x y (appendPair w (cp r k) (cp r l)) n := by
  refine ⟨edges_append locks.edges new,?_,?_⟩
  · intro a b c hit
    rcases (meets_append _ _ _ _ _).mp hit with m|⟨p,q⟩
    · exact locks.base a b c m
    obtain ⟨rfl,rfl⟩ := pair_split p
    obtain rfl := (pair_split q).2
    exact new.bottom
  · intro a b c hit li d dn
    apply meets_mono (append_pre _ _ _)
    rcases (meets_append _ _ _ _ _).mp hit with m|⟨p,q⟩
    · exact locks.path a b c m li d dn
    obtain ⟨rfl,rfl⟩ := pair_split p
    obtain rfl := (pair_split q).2
    exact new.path li d dn

def Rungs (P : RawPlan M) (L W y : M.obj) (n w r l : N M) :=
  IU4102.lim (rank P.I r) → ∀ d : N M, d < n →
    TargetUsed w (slot P L W r (rawPath (rank P.I r) y l) d)

/-- Failure of a single finite list of signs and digits to have a
fresh physical source, either on a free roster or under one actual
parent. There is no graph, extension strategy or landing condition. -/
def Scarce (P : RawPlan M) (L W x y : M.obj) (n w r l : N M) :=
  (unaddressed P.a L (rank P.I r) ∧ ¬ ∃ k, FitsAt P L W x y n w r k l) ∨
  ∃ (u : M.obj) (j : N M) (p : M.obj), M.mem u P.a ∧ IU4102.rel L u j.v (rank P.I r) ∧ IU4103.maps p j.v M.omega ∧
    (∀ d : N M, let k := slotNumber W (rank P.I r) p j d
      ¬ SourceUsed w (cp r k) → ClosedShape P L W (appendPair w (cp r k) (cp r l))) ∧
    ¬ ∃ d, FitsAt P L W x y n w r (slotNumber W (rank P.I r) p j d) l

def Gap (P : RawPlan M) (L W x y : M.obj) (n : N M) :=
  ∃ w r l : N M, Stage P L W x y n w ∧ active P r ∧ ¬ TargetUsed w (cp r l) ∧
    IU4101AddressedFreshMatch.Covered P L W w r l ∧ Rungs P L W y n w r l ∧
    Scarce P L W x y n w r l

theorem insert_slot (trees : AddressTrees M.omega P.a L W)
    (no : ¬ Gap P L W x y n)
    (st : Stage P L W x y n w) (ar : active P r) (fresh : ¬ TargetUsed w (cp r l))
    (parents : IU4101AddressedFreshMatch.Covered P L W w r l) (rs : Rungs P L W y n w r l) :
    ∃ v, Pre w v ∧ Stage P L W x y n v ∧ TargetUsed v (cp r l) := by
  have ok : ¬ Scarce P L W x y n w r l := fun g => no ⟨w,r,l,st,ar,fresh,parents,rs,g⟩
  obtain ⟨U,a,c⟩ := actual_temporary_completion trees st.1
  have add (k : N M) (fits : FitsAt P L W x y n w r k l)
      (sh : ClosedShape P L W (appendPair w (cp r k) (cp r l))) :
      ∃ v, Pre w v ∧ Stage P L W x y n v ∧ TargetUsed v (cp r l) :=
    ⟨_,append_pre _ _ _,⟨sh,append_locks st.2 fits⟩,_,(meets_append _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  by_cases free : unaddressed P.a L (rank P.I r)
  · have haveVertex : ∃ k, FitsAt P L W x y n w r k l :=
      Classical.byContradiction fun f => ok (.inl ⟨free,f⟩)
    obtain ⟨k,f⟩ := haveVertex
    exact add k f (free_fresh_match ar free a st.1 c f.fresh fresh).2.1
  unfold unaddressed at free
  obtain ⟨u,m,ua,rel⟩ := Classical.byContradiction free
  have mw : M.mem m M.omega := by
    have lim := (IU4103.typed trees.ladders.1 rel.choose_spec.1).1.2
    exact (trees.spaced.omegaSlots u ua lim m).mp ⟨_,rel⟩
  let j : N M := ⟨m,mw⟩
  obtain ⟨p,maps,choose⟩ := IU4101AddressedFreshMatch.addressed_fresh_match trees ua ar
    (d:=j) rel a st.1 c fresh parents
  have haveChild : ∃ z, FitsAt P L W x y n w r (slotNumber W (rank P.I r) p j z) l :=
    Classical.byContradiction fun f => ok (.inr ⟨u,j,p,ua,rel,maps,fun z g => (choose z g).2.1,f⟩)
  obtain ⟨d,f⟩ := haveChild
  exact add _ f (choose d f.fresh).2.1

end IU4101Lock
