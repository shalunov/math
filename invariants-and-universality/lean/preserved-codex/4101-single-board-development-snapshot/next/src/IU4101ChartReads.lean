import IU4101ChartSuccessor
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift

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


variable {u v : N M} {Z : M.obj}

theorem actual_equal (d t : M.obj) (u k l : N M) :
    ActualRoot s.P s.B s.C s.E d u k = ActualRoot s.P s.B s.C s.E t u l ↔
      valueClass s.B s.C s.E d (rank s.P.I u) k = valueClass s.B s.C s.E t (rank s.P.I u) l :=
  ⟨fun e => (op_inj (op_inj e).2).2,
    fun e => congrArg (fun z => M.ordered (pathValue (single u)) (M.ordered (1 : N M).v z)) e⟩

theorem member_subset (d t : M.obj) (u r k l : N M) :
    (∀ x, MemberRead s.P s.B s.C s.E d u r k x → MemberRead s.P s.B s.C s.E t u r l x) ↔
    (∀ y, M.mem y (classSet s d (rank s.P.I u) (rank s.P.I r) k) →
      M.mem y (classSet s t (rank s.P.I u) (rank s.P.I r) l)) := by
  constructor
  · intro sub y mem
    obtain ⟨n,p,rfl⟩ := (child_mem s _ _ _ _ _).mp mem
    obtain ⟨m,q,e⟩ := sub _ ⟨n,p,rfl⟩
    exact (child_mem s _ _ _ _ _).mpr ⟨m,q,(actual_equal s d t u n m).mp e⟩
  rintro sub x ⟨n,p,rfl⟩
  obtain ⟨m,q,e⟩ := (child_mem s _ _ _ _ _).mp
    (sub _ ((child_mem s _ _ _ _ _).mpr ⟨n,p,rfl⟩))
  exact ⟨m,q,(actual_equal s d t u n m).mpr e⟩

theorem lifted_eq (au : active s.P u) (av : active s.P v) (uv : IU4102.le (rank s.P.I u) (rank s.P.I v))
    (d t : M.obj) (k l : N M) :
    liftAt s.P s.B s.C s.E d u v (actualName u k) = liftAt s.P s.B s.C s.E t u v (actualName u l) ↔
      valueClass s.B s.C s.E d (rank s.P.I u) k = valueClass s.B s.C s.E t (rank s.P.I u) l := by
  rw [IU4101Lock.cross_lift s.trees.height au av uv,actual_root_of_name au,actual_root_of_name au,
    actual_equal]

theorem parent_subset (av : active s.P v) (pr : IU4102.succ (rank s.P.I u) (rank s.P.I v))
    (au : active s.P u) (pZ : IU4102.val s.T (rank s.P.I v) Z) (d t : M.obj) (k l : N M) :
    (∀ x, ParentRead s.P s.B s.C s.E d Z u k x → ParentRead s.P s.B s.C s.E t Z u l x) ↔
    (∀ i, M.mem i (rank s.P.I v) → ∀ y, M.mem y (ancestors s d Z i k) → M.mem y (ancestors s t Z i l)) := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have pl := diag.layout.plan _ _ _ pZ pr
  obtain ⟨_,_,one⟩ := parent_rank s pr pZ
  constructor
  · intro sub i iv y mem
    obtain ⟨n,p,rfl⟩ := (parent_mem s _ _ _ _ _).mp mem
    obtain ⟨a,rfl,aa⟩ := index_at s.P (s.trees.height.1 _ (active_mem av) _ iv)
    obtain ⟨b,m,ba,q,e⟩ := sub _ ⟨a,n,aa,p,rfl⟩
    have eq := (one _ _ _ p).trans (one _ _ _ q).symm
    have ab : a = b := N.ext (IU4103.unique s.P.index (eq ▸ aa) ba)
    subst b
    exact (parent_mem s _ _ _ _ _).mpr ⟨m,q,(lifted_eq s aa au (pl.typed _ _ _ p).2.1 _ _ _ _).mp e⟩
  rintro sub x ⟨a,n,aa,p,rfl⟩
  have le := (pl.typed _ _ _ p).2.1
  obtain ⟨m,q,e⟩ := (parent_mem s _ _ _ _ _).mp
    (sub _ ((pr _).mpr le) _ ((parent_mem s _ _ _ _ _).mpr ⟨n,p,rfl⟩))
  exact ⟨a,m,aa,q,(lifted_eq s aa au le _ _ _ _).mpr e⟩

theorem read_kernel (av : active s.P v) (pr : IU4102.succ (rank s.P.I u) (rank s.P.I v))
    (au : active s.P u) (pZ : IU4102.val s.T (rank s.P.I v) Z)
    (hd : M.mem d s.P.X) (ht : M.mem t s.P.X) (k l : N M) :
    (∀ x, actualRho s.P s.B s.C s.E d Z u v k x = actualRho s.P s.B s.C s.E t Z u v l x) ↔
      ActualRoot s.P s.B s.C s.E d v k = ActualRoot s.P s.B s.C s.E t v l := by
  rw [actual_equal,successor_test s (active_mem av) pr pZ hd ht]
  have ma := member_subset s d t u v k l
  have mb := member_subset s t d u v l k
  have pa := parent_subset s av pr au pZ d t k l
  have pb := parent_subset s av pr au pZ t d l k
  simp only [actualRho,rho_bits_eq]
  constructor
  · intro e
    refine ⟨M.ext _ _ fun y => ⟨ma.mp (fun x => (e x).1.mp) y,mb.mp (fun x => (e x).1.mpr) y⟩,?_⟩
    exact fun i hi => M.ext _ _ fun y => ⟨pa.mp (fun x => (e x).2.mp) i hi y,
      pb.mp (fun x => (e x).2.mpr) i hi y⟩
  rintro ⟨eq,ep⟩ x
  exact ⟨⟨ma.mpr (fun _ e => eq ▸ e) x,mb.mpr (fun _ e => eq.symm ▸ e) x⟩,
    ⟨pa.mpr (fun i hi _ e => ep i hi ▸ e) x,pb.mpr (fun i hi _ e => (ep i hi).symm ▸ e) x⟩⟩

end IU4101Chart
