import IU4101ChartMinimum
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


variable {i v : M.obj}

theorem swap_view (b : Book M) (eq : SameView b d t i k l) : SameView b t d i l k :=
  ⟨eq.1.symm,eq.2.1.symm,fun j hj => (eq.2.2 j (eq.2.1.symm ▸ hj)).symm⟩

theorem swap_earlier (e : Earlier s h d t v) : Earlier s h t d v :=
  ⟨e.right,e.left,e.here,lower_symm _ e.below,fun i iv k l =>
    ⟨fun p => ((e.old i iv l k).mp (swap_view _ p)).symm,
     fun p => swap_view _ ((e.old i iv l k).mpr p.symm)⟩⟩

def answer (s : Setting M) (h : Batch M) (d i v : M.obj) (k n : N M) :=
  let w := term (bookOf s h) d i n
  let u := allPacket s.P s.L s.W s.B s.C s.E d v k
  bit h.table (edgeWord (rankIndex s.P v) (lo w) (restriction s.P s.T s.B s.C s.E d (withTests u (hi w))))

theorem answer_read (act : Actual s h D₀) (va : M.mem v s.P.a) (pr : IU4102.succ i v) (d : M.obj) (k n : N M) :
    M.mem n.v (rawPath v (prepared (bookOf s h) d) k) ↔ answer s h d i v k n = 1 :=
  (succ_mask va pr (prepared_mem _ (native_data s h act).2 d) k n).symm.trans
    (canonical_edge (b:=(0 : N M).v) act.raw h.table s.trees s.zero s.allocation
      (s.trees.height.1 _ va _ (IU4103.succMem pr)) va pr n k)

def seenSet (s : Setting M) (h : Batch M) (d i v : M.obj) (k : N M) :=
  classSet s (prepared (bookOf s h) d) i v k

theorem seen_subset (act : Actual s h D₀) (e : Earlier s h d t v) (pr : IU4102.succ i v) (k l : N M) :
    (∀ y, M.mem y (seenSet s h d i v k) → M.mem y (seenSet s h t i v l)) ↔
    ∀ n m : N M, SameView (bookOf s h) d t i n m →
      answer s h d i v k n = 1 → answer s h t i v l m = 1 := by
  have iv := IU4103.succMem pr
  have ia := s.trees.height.1 _ e.here _ iv
  constructor
  · intro sub n m eq yes
    have p := (answer_read s h act e.here pr d k n).mpr yes
    have y := (child_mem s _ i _ _ _).mpr ⟨n,p,rfl⟩
    obtain ⟨m',q,r⟩ := (child_mem s _ _ _ _ _).mp (sub _ y)
    have same := view_unique s h act e.right ia ((e.old _ iv n m').mpr r) eq
    subst m'
    exact (answer_read s h act e.here pr t l m).mp q
  intro run y hy
  obtain ⟨n,p,rfl⟩ := (child_mem s _ _ _ _ _).mp hy
  obtain ⟨m,eq⟩ := earlier_pair s h act e iv n
  have q := run n m eq ((answer_read s h act e.here pr d k n).mp p)
  exact (child_mem s _ _ _ _ _).mpr ⟨m,(answer_read s h act e.here pr t l m).mpr q,(e.old _ iv n m).mp eq⟩

def lookups (s : Setting M) (h : Batch M) (d t i v : M.obj) (k l : N M) :=
  ∀ n m : N M, SameView (bookOf s h) d t i n m → answer s h d i v k n = answer s h t i v l m

theorem seen_exact (act : Actual s h D₀) (e : Earlier s h d t v) (pr : IU4102.succ i v) (k l : N M) :
    seenSet s h d i v k = seenSet s h t i v l ↔ lookups s h d t i v k l := by
  have a := seen_subset s h act e pr k l
  have b := seen_subset s h act (swap_earlier s h e) pr l k
  constructor
  · intro eq n m match'
    have u := a.mp (fun _ p => eq ▸ p) n m match'
    have w := b.mp (fun _ p => eq.symm ▸ p) m n (swap_view _ match')
    have bitBound (d : M.obj) (k n : N M) : answer s h d i v k n = 0 ∨ answer s h d i v k n = 1 :=
      IU4101RawNameCircuit.bit_cases _ _
    rcases bitBound d k n with z|o
    · rcases bitBound t l m with z'|o'
      · exact z.trans z'.symm
      exact (nz ((w o').symm.trans z)).elim
    exact o.trans (u o).symm
  intro eq
  exact M.ext _ _ fun y => ⟨a.mpr (fun n m p g => (eq n m p).symm.trans g) y,
    b.mpr (fun m n p g => (eq n m (swap_view _ p)).trans g) y⟩

end IU4101Chart
