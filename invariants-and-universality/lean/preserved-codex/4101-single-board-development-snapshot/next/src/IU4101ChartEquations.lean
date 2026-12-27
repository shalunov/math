import IU4101ChartIncidence
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101PhysicalPacketRoster IU4101RankLabelledDemands IU4101LimitMarkerDigits IU4101PhysicalLabelWord

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101TypedGuardTests IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords
open IU4101PhysicalFreeze IU4101CoreRequestSequence IU4101SingleMatching IU4101SingleTreeDock
open IU4101TemporaryTreeCompletion IU4101MatchingCertificate IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
open IU4101FiniteRenderBorel IU4101CircuitExtension IU4101UniformRawLeaf
open IU4101LimitRungClasses IU4101UniformRankEquations IU4101MarkerSpine IU4101LookupPoolAlignment
noncomputable section
namespace IU4101Chart
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

variable (s : Setting M) (h : Batch M) {D₀ d t x y : M.obj} {a b r k l n m j : N M}


variable {i v Z : M.obj}

def carries (s : Setting M) (h : Batch M) (d t v Z : M.obj) (k l : N M) :=
  ∀ i, M.mem i v → ∀ n : N M, ParentCoord Z k.v i n.v →
    ∃ m : N M, ParentCoord Z l.v i m.v ∧ SameView (bookOf s h) d t i n m

theorem parent_forwarding (e : Earlier s h d t v) (Z : M.obj) (k l : N M) :
    (∀ i, M.mem i v → ∀ y, M.mem y (ancestors s (prepared (bookOf s h) d) Z i k) →
      M.mem y (ancestors s (prepared (bookOf s h) t) Z i l)) ↔ carries s h d t v Z k l := by
  constructor
  · intro sub i iv n p
    obtain ⟨m,u,eq⟩ := (parent_mem s _ _ _ _ _).mp (sub i iv _ ((parent_mem s _ _ _ _ _).mpr ⟨n,p,rfl⟩))
    exact ⟨m,u,(e.old _ iv _ _).mpr eq⟩
  intro ok i iv y mem
  obtain ⟨n,p,rfl⟩ := (parent_mem s _ _ _ _ _).mp mem
  obtain ⟨m,u,eq⟩ := ok _ iv n p
  exact (parent_mem s _ _ _ _ _).mpr ⟨m,u,(e.old _ iv _ _).mp eq⟩

theorem successor_item (act : Actual s h D₀) (e : Earlier s h d t v) (pr : IU4102.succ i v)
    (k l : N M) :
    item (bookOf s h) d v k = item (bookOf s h) t v l ↔
      lookups s h d t i v k l ∧ carries s h d t v (read M s.T v) k l ∧ carries s h t d v (read M s.T v) l k := by
  have prep := prepared_mem _ (native_data s h act).2
  refine (successor_test s e.here pr (plane_at s e.here pr) (prep d) (prep t) k l).trans
    (and_congr (seen_exact s h act e pr k l) ?_)
  rw [← parent_forwarding s h e,← parent_forwarding s h (swap_earlier s h e)]
  exact ⟨fun a => ⟨fun i iv _ w => a i iv ▸ w,fun i iv _ w => (a i iv).symm ▸ w⟩,
    fun a i iv => M.ext _ _ (fun y => ⟨a.1 i iv y,a.2 i iv y⟩)⟩

def rungs (s : Setting M) (h : Batch M) (d t : M.obj) (r k l : N M) :=
  ∀ n : N M, SameView (bookOf s h) d t (rank s.P.I (rungIndex s.P s.L r n))
      (pathSlot s d r k n) (pathSlot s t r l n)

theorem limit_views (act : Actual s h D₀) (e : Earlier s h d t (rank s.P.I r))
    (hr : Lim s r) (k l : N M) :
    item (bookOf s h) d (rank s.P.I r) k = item (bookOf s h) t (rank s.P.I r) l ↔
      rungs s h d t r k l := by
  refine (limit_item s h act hr d t k l).trans (forall_congr' (fun n => ?_))
  have lt := ladderRankBelow s.trees.ladders (rung_info s hr.1 hr.2 n).2
  exact (e.old _ lt _ _).symm

theorem successor_display (pr : IU4102.succ i v) (d t : M.obj) (k l : N M) :
    SameView (bookOf s h) d t v k l ↔
    Display s.P s.B s.C s.E d t (rankIndex s.P v) (allPacket s.P s.L s.W s.B s.C s.E d v k)
      (allPacket s.P s.L s.W s.B s.C s.E t v l) := by
  have nv : ¬ IU4102.void v := fun a => a _ (IU4103.succMem pr)
  have nl : ¬ IU4102.lim v := fun a => a.2 ⟨_,pr⟩
  simp only [SameView,width,IU4101Fusion.letter,term,bookOf,lowerView,ite_eq_right nv,
    ite_eq_right nl,lo_cp,hi_cp,Display,Cross]

end IU4101Chart
