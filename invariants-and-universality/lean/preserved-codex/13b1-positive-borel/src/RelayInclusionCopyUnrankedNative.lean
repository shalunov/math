import RelayOldAttemptNodesNative
import RelayInclusionOriginalTreeNative
import RelayActualBranchProviderNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V M : ZFCModel.{0}}

/-- Every node and extension belongs to the image of the original tree,
even though the sequence S as a whole may be new. -/
theorem actual_inclusion_branch_on_original_tree
    {L O E J π Q A R μ : V.obj} {T ν S : M.obj}
    (e : Inclusion V M)
    (em : ∀ i, V.mem i V.omega → ∃ q, V.atPair E i q ∧ V.Map q V.omega (V.app L i))
    (ef : ∀ i a b, V.atPair E i a → V.atPair E i b → a = b)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (r : ∀ x, V.mem x R ↔ ActualAttemptNode V V.omega V.empty O E J π Q x)
    (m : ∀ x y, V.atPair μ x y ↔ V.mem x R ∧ V.mem y R ∧ ActualAttemptExtends V x y)
    (t : ∀ x, M.mem x T → ActualAttemptNode M M.omega M.empty (e.j O) (e.j E) (e.j J) (e.j π) (e.j Q) x)
    (u : ∀ x y, M.mem x T → M.mem y T → M.atPair ν x y → ActualAttemptExtends M x y)
    (sm : M.Map S M.omega T)
    (branch : ∀ k, M.mem k M.omega → M.atPair ν (M.app S (M.succ k)) (M.app S k)) :
    M.Map S M.omega (e.j R) ∧
      ∀ k, M.mem k M.omega → M.atPair (e.j μ) (M.app S (M.succ k)) (M.app S k) := by
  have old k (kw : M.mem k M.omega) : ∃ a, V.mem a R ∧ e.j a = M.app S k := by
    obtain ⟨a,eq,node⟩ := actual_inclusion_old_attempt e em ef bd (t _ (sm.2 _ kw).1)
    exact ⟨a,(r _).mpr node,eq⟩
  refine ⟨⟨sm.1,fun k kw => ⟨(e.members _ _).mpr (old _ kw),(sm.2 _ kw).2⟩⟩,?_⟩
  intro k kw
  have sw := M.laws.infinity.1.2 _ kw
  have step := u _ _ (sm.2 _ sw).1 (sm.2 _ kw).1 (branch _ kw)
  obtain ⟨a,ar,ak⟩ := old _ sw
  obtain ⟨b,br,bk⟩ := old _ kw
  rw [← ak,← bk] at step ⊢
  exact (e.graph _ _ _).mpr ((m _ _).mpr ⟨ar,br,actual_inclusion_attempt_extends e step⟩)

/-- An ordinal rank in the original model would give a membership descent
in the receiving model. This uses only the original rank function. -/
theorem actual_inclusion_branch_excludes_rank {R μ : V.obj} {S : M.obj}
    (e : Inclusion V M) (sm : M.Map S M.omega (e.j R))
    (branch : ∀ k, M.mem k M.omega → M.atPair (e.j μ) (M.app S (M.succ k)) (M.app S k)) :
    ¬ ∃ θ r, V.Ordinal θ ∧ V.Map r R θ ∧
      ∀ x y, V.mem x R → V.mem y R → V.atPair μ x y → V.mem (V.app r x) (V.app r y) := by
  rintro ⟨θ,r,_,rm,drop⟩
  obtain ⟨Z,zm,zr⟩ := actual_path_roster sm (lift_map e rm)
  apply model_no_membership_descent zm
  intro k kw
  have sw := M.laws.infinity.1.2 _ kw
  have h := branch _ kw
  obtain ⟨x,xr,xk⟩ := (e.members _ _).mp (sm.2 _ sw).1
  obtain ⟨y,yr,yk⟩ := (e.members _ _).mp (sm.2 _ kw).1
  rw [← xk,← yk] at h
  rw [zr _ sw,zr _ kw,← xk,← yk,lift_app e rm xr,lift_app e rm yr]
  exact (e.mem _ _).mpr (drop _ _ xr yr ((e.graph _ _ _).mp h))

/-- The original enumeration graph and the original bounds suffice in the
larger model. There is no requirement that all new functions be old. -/
theorem actual_inclusion_copy_inputs {L O E J F A U : V.obj} (e : Inclusion V M)
    (orig : OriginalTreeDiagram V L O J F)
    (forward : ∀ i j, V.atPair O i j → V.mem i j)
    (trans : ∀ i j k, V.atPair O i j → V.atPair O j k → V.atPair O i k)
    (lm : V.Map L V.omega U)
    (em : ∀ i, V.mem i V.omega → ∃ q, V.atPair E i q ∧ V.Map q V.omega (V.app L i))
    (ef : ∀ i a b, V.atPair E i a → V.atPair E i b → a = b)
    (edom : ∀ i a, V.atPair E i a → V.mem i V.omega)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A) :
    OriginalTreeDiagram M (e.j L) (e.j O) (e.j J) (e.j F) ∧
    (∀ i j, M.atPair (e.j O) i j → M.mem i j) ∧
    (∀ i j k, M.atPair (e.j O) i j → M.atPair (e.j O) j k → M.atPair (e.j O) i k) ∧
    M.Map (e.j L) M.omega (e.j U) ∧
    (∀ i, M.mem i M.omega → ∃ q, M.atPair (e.j E) i q ∧ M.Map q M.omega (M.app (e.j L) i)) ∧
    (∀ i a b, M.atPair (e.j E) i a → M.atPair (e.j E) i b → a = b) ∧
    (∀ i a, M.atPair (e.j E) i a → M.mem i M.omega) ∧
    (∀ i, M.mem i M.omega → M.sub (M.app (e.j L) i) (e.j A)) := by
  refine ⟨actual_inclusion_original_tree e orig lm trans,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j ij
    obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e ij
    exact (e.mem _ _).mpr (forward _ _ ab)
  · intro i j k ij jk
    obtain ⟨a,b,rfl,rfl,ab⟩ := actual_inclusion_graph_entry e ij
    obtain ⟨b',c,be,rfl,bc⟩ := actual_inclusion_graph_entry e jk
    obtain rfl := e.inj _ _ be
    exact (e.graph _ _ _).mpr (trans _ _ _ ab bc)
  · rw [← e.natural]
    exact lift_map e lm
  · intro i iw
    obtain ⟨a,aw,rfl⟩ := actual_inclusion_nat e iw
    obtain ⟨q,aq,qm⟩ := em _ aw
    rw [lift_app e lm aw,← e.natural]
    exact ⟨_,(e.graph _ _ _).mpr aq,lift_map e qm⟩
  · intro i a b ia ib
    obtain ⟨j,c,rfl,rfl,jc⟩ := actual_inclusion_graph_entry e ia
    obtain ⟨k,d,eq,rfl,kd⟩ := actual_inclusion_graph_entry e ib
    obtain rfl := e.inj _ _ eq
    exact congrArg e.j (ef _ _ _ jc kd)
  · intro i a ia
    obtain ⟨j,b,rfl,_,jb⟩ := actual_inclusion_graph_entry e ia
    rw [← e.natural]
    exact (e.mem _ _).mpr (edom _ _ jb)
  · intro i iw
    obtain ⟨a,aw,rfl⟩ := actual_inclusion_nat e iw
    rw [lift_app e lm aw]
    exact IU13B1.Large.sub_image e (bd _ aw)

end IU13B2.Dyadic.InternalTree.Loom
