import DouchaIntervalGeometry16410
import DouchaComponentBalance16410

/-! The local Slutsky balance clauses at one verified insertion.
No construction of a contracted child is encoded in the assumptions. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

private def DepthBound (M : ZFCModel.{0}) (path depth z d i : M.obj) : Prop :=
  ∀ x y, M.atPair path i x → M.atPair depth x y → (i = z ∧ y = d) ∨ M.mem y d

private theorem dDepthBound (M : ZFCModel.{0}) (path depth z d i : Nat) :
    M.D (fun s => DepthBound M (s path) (s depth) (s z) (s d) (s i)) := by
  unfold DepthBound
  sets16410

/-- Along a genuine parent path, every proper ancestor has strictly
smaller recorded depth. Both the trace and induction are internal. -/
theorem ancestor_depth_lt {N space parent depth traces s t : M.obj}
    (T : InternalParentCode M N space parent depth traces) (sN : M.mem s N)
    (A : ProperAncestor M depth traces s t) : M.mem (M.app depth t) (M.app depth s) := by
  classical
  obtain ⟨k,kD,ne,hit⟩ := A
  by_cases root : s = M.empty
  · subst s
    rw [T.depthRoot] at kD
    exact (ne (((M.mem_succ _ _).mp kD).elim (fun bad => (M.laws.empty_spec _ bad).elim) id)).elim
  · let d := M.app depth s
    let path := M.app traces s
    have P := T.runs s sN
    have sdω := M.laws.infinity.1.2 _ P.length
    have all : ∀ i, M.mem i M.omega → DepthBound M path depth M.empty d i := by
      refine M.induct (push path (push depth (push M.empty (M.env d))))
        (fun e => DepthBound M (e 1) (e 2) (e 3) (e 4) (e 0))
        (dDepthBound M 1 2 3 4 0) ?_ ?_
      · intro x y px dy
        have xs := (map_at P.map px).symm.trans P.start
        exact .inl ⟨rfl,(map_at T.depthMap (xs ▸ dy)).symm⟩
      · intro i _ ih x y px dy
        change M.atPair path (M.succ i) x at px
        have bound : M.mem (M.succ i) (M.succ d) := (pair_domain P.map px).1
        have im := insertion_predecessor_row P.length bound
        have atI := (M.mem_succ _ _).mpr (.inl im)
        have xI := (P.map.2 i atI).1
        have oldRead := (P.map.2 i atI).2
        have depRead := (T.depthMap.2 _ xI).2
        have next : x = M.app parent (M.app path i) :=
          (map_at P.map px).symm.trans (P.step i im)
        have yEq := (map_at T.depthMap (next ▸ dy)).symm
        have step (h : M.app path i ≠ M.empty) :
            M.mem y (M.app depth (M.app path i)) := by
          have e := T.depthStep _ xI h
          exact e.symm ▸ (M.mem_succ _ _).mpr (.inr yEq)
        apply Or.inr
        rcases ih _ _ oldRead depRead with ⟨z,e⟩|lt
        · change i = M.empty at z
          have no : M.app path i ≠ M.empty := fun h =>
            root (P.start.symm.trans (z ▸ h))
          exact e ▸ step no
        · by_cases h : M.app path i = M.empty
          · have eq : y = M.app depth (M.app path i) :=
              yEq.trans (congrArg (M.app depth) ((congrArg (M.app parent) h).trans
                (T.parentRoot.trans h.symm)))
            exact eq.symm ▸ lt
          · exact M.omega_ord.2.1 _ P.length _ lt _ (step h)
    have tN := (pair_domain P.map hit).2
    rcases all k (M.omega_ord.1 _ sdω _ kD) t _ hit (T.depthMap.2 _ tN).2 with ⟨e,_⟩|lt
    · exact (ne e).elim
    · exact lt

/-- Original depth-ordered overlap test of clause (iv), read from
strict ancestry and the actual node depths. -/
theorem depth_oriented_overlap (M : ZFCModel.{0}) {N space parent depth paths lo hi s t i : M.obj}
    (T : InternalParentCode M N space parent depth paths)
    (G : TreeIntervalGeometry M N depth paths lo hi)
    (sN : M.mem s N) (tN : M.mem t N)
    (order : M.app depth t = M.app depth s ∨ M.mem (M.app depth t) (M.app depth s))
    (sIn : InNode M lo hi s i) (tIn : InNode M lo hi t i) :
    s = t ∨ ProperAncestor M depth paths s t := by
  rcases G.laminar s t i sN tN sIn tIn with e|a|a
  · exact .inl e
  · exact .inr a
  · have lt := ancestor_depth_lt T tN a
    rcases order with e|h
    · exact (not_self M _ (e ▸ lt)).elim
    · exact (not_self M _ (M.omega_ord.2.1 _ (T.depthMap.2 _ tN).1 _ lt _ h)).elim

/-- The local endpoint, factor, and two residual balance tests
on one literal internal evaluation-tree code. -/
structure EvalLocalLaw (M : ZFCModel.{0}) (B L R n w flags N depth paths lo hi : M.obj) : Prop where
  geometry : TreeIntervalGeometry M N depth paths lo hi
  endpoints : ∀ t, M.mem t N → t ≠ M.empty → EndsZero M B w flags lo hi t
  factor : ResidueInFactor M L R w N depth paths lo hi
  components : ResidueComponentLaw M n flags N depth paths lo hi
  neighbors : ResidueNeighborLaw M flags N depth paths lo hi

/-- Actual local balance preservation across one checked leaf
insertion. All additional inputs are explicit original padded
boundary or row facts, not a new tree-existence hypothesis. -/
theorem local_law_of_insertion (U : GroupCode M)
    {B L R n w tags flags p a b v colour m q tag' flag' p' lift before after
      N space parent depth paths lo hi val space' parent' depth' paths' lo' hi' val' attach last : M.obj}
    (P : PaddedCollapse M U B L R n w tags flags p a b v colour m q tag' flag' p' lift before after)
    (T : InternalEvalTreeCode M U B m p' N space parent depth paths lo hi val)
    (J : EvalInsertion M U B n p N space parent depth paths lo hi val
      space' parent' depth' paths' lo' hi' val' attach a b m lift)
    (old : EvalLocalLaw M B L R m q flag' N depth paths lo hi)
    (hn : M.mem n M.omega) (ab : M.mem a b) (bn : M.mem b (M.succ n)) (bv : M.mem v B)
    (W : M.Map w n U.carrier)
    (zeroBase : ∀ i, M.mem i n → M.app flags i = M.empty → M.mem (M.app w i) B)
    (exterior : ∃ i, M.mem i b ∧ ¬M.mem i a ∧ OutsideAt M w B i)
    (leftFlag : ∀ i, a = M.succ i → M.app flags i ≠ M.empty)
    (rightFlag : M.mem b n → M.app flags b ≠ M.empty)
    (lastEq : b = M.succ last)
    (firstZero : M.mem (M.app w a) B → M.app flags a = M.empty)
    (lastZero : M.mem (M.app w last) B → M.app flags last = M.empty)
    (wholeFactor : (∀ i, M.mem i b → ¬M.mem i a → M.mem (M.app w i) L) ∨
                   (∀ i, M.mem i b → ¬M.mem i a → M.mem (M.app w i) R)) :
    EvalLocalLaw M B L R n w flags (M.succ N) depth' paths' lo' hi' :=
  ⟨insertion_preserves_interval_geometry U P T J hn ab bn bv old.geometry old.endpoints,
   insertion_preserves_endpoint_labels U P T J hn bv old.endpoints lastEq firstZero lastZero,
   insertion_preserves_residue_factors U P J hn old.factor wholeFactor,
   insertion_preserves_component_balance U hn ab bn P T J W zeroBase exterior leftFlag rightFlag old.components,
   insertion_preserves_neighbor_balance U P T J hn leftFlag rightFlag old.neighbors⟩

end IU16410.DouchaMixed
