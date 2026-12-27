import IU4101ChartValues
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster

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

def classSet (s : Setting M) (d i v : M.obj) (k : N M) :=
  selected (bank s i) d (rawPath v d k)

def ancestors (s : Setting M) (d Z r : M.obj) (k : N M) := parentSet (bank s r) Z r d k

theorem plane_at (va : M.mem v s.P.a) (pr : IU4102.succ i v) : IU4102.val s.T v (read M s.T v) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  exact legal_read_old diag.layout.parents ⟨va,i,pr⟩

theorem parent_rank (pr : IU4102.succ i v) (pZ : IU4102.val s.T v Z) :
    ∃ r, M.mem r v ∧ ∀ l w n, ParentCoord Z l w n → w = r := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have pl := diag.layout.plan _ _ _ pZ pr
  by_cases a : ∃ l w n, ParentCoord Z l w n
  · obtain ⟨l,w,n,h⟩ := a
    exact ⟨w,(pr w).mpr (pl.typed _ _ _ h).2.1,fun k t m e =>
      physicalParentRank s.P.H s.trees.ladders diag.spaced
        ((diag.parents v Z k t m pZ).mp e) ((diag.parents v Z l w n pZ).mp h)⟩
  exact ⟨i,IU4103.succMem pr,fun l w n h => (a ⟨l,w,n,h⟩).elim⟩

theorem successor_test (va : M.mem v s.P.a) (pr : IU4102.succ i v) (pZ : IU4102.val s.T v Z)
    (hd : M.mem d s.P.X) (ht : M.mem t s.P.X) (k l : N M) :
    valueClass s.B s.C s.E d v k = valueClass s.B s.C s.E t v l ↔
      classSet s d i v k = classSet s t i v l ∧
      ∀ r, M.mem r v → ancestors s d Z r k = ancestors s t Z r l := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  obtain ⟨r,rv,only⟩ := parent_rank s pr pZ
  have ia := s.trees.height.1 _ va _ (IU4103.succMem pr)
  have ra := s.trees.height.1 _ va _ rv
  obtain ⟨J,u⟩ := IU4103.total diag.family hd
  obtain ⟨K,w⟩ := IU4103.total diag.family ht
  obtain ⟨f,a⟩ := IU4103.total ((diag.eval _ _).mp u).2.1 va
  obtain ⟨g,b⟩ := IU4103.total ((diag.eval _ _).mp w).2.1 va
  have e := compare_with_parent diag s.tower s.trees.ladders s.trees.height ia va pr rv pZ only
    (bank s i) (bank s r) (bank_compare s ia) (bank_compare s ra) u w a b k l
  have pl := diag.layout.plan _ _ _ pZ pr
  have pc := parent_set_eq (r:=r) (D:=d) (U:=t) pl (bank s r) k l
  refine ((bank_compare s va u w a b k l).symm.trans e).trans (and_congr Iff.rfl (pc.symm.trans ?_))
  constructor
  · intro eq z _
    by_cases h : z = r
    · subst z
      exact eq
    apply M.ext
    intro y
    unfold ancestors
    rw [parent_set_mem,parent_set_mem]
    exact ⟨fun ⟨_,e,_⟩ => (h (only _ _ _ e)).elim,fun ⟨_,e,_⟩ => (h (only _ _ _ e)).elim⟩
  exact fun e => e r rv

theorem child_mem (d i v : M.obj) (k : N M) (y : M.obj) :
    M.mem y (classSet s d i v k) ↔
      ∃ n : N M, M.mem n.v (rawPath v d k) ∧ y = valueClass s.B s.C s.E d i n :=
  selected_membership _ _ _ _

theorem parent_mem (d Z v : M.obj) (k : N M) (y : M.obj) :
    M.mem y (ancestors s d Z v k) ↔
      ∃ n : N M, ParentCoord Z k.v v n.v ∧ y = valueClass s.B s.C s.E d v n :=
  parent_set_mem _ _ _ _ _ _

end IU4101Chart
