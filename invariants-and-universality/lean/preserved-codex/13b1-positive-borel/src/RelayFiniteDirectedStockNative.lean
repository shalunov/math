import RelayScalarOriginalCopyMountNative
import RelayLimitInternalFiniteBoundNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

structure CodedDirected (M : ZFCModel.{0}) (I R : M.obj) : Prop where
  reflexive : ∀ i, M.mem i I → M.atPair R i i
  transitive : ∀ i j k, M.atPair R i j → M.atPair R j k → M.atPair R i k
  directed : ∀ i j, M.mem i I → M.mem j I →
    ∃ k, M.mem k I ∧ M.atPair R i k ∧ M.atPair R j k

theorem actual_directed_finite_image_bound {I R n f s : M.obj}
    (D : CodedDirected M I R) (nw : M.mem n M.omega)
    (fm : M.Map f n I) (si : M.mem s I) :
    ∃ k, M.mem k I ∧ M.atPair R s k ∧ ∀ i, M.mem i n → M.atPair R (M.app f i) k := by
  let P := fun q : Nat → M.obj =>
    StageLE M (q 0) (q 1) → ∃ k, M.mem k (q 2) ∧ M.atPair (q 3) (q 5) k ∧
      ∀ i a, M.mem i (q 0) → M.atPair (q 4) i a → M.atPair (q 3) a k
  have form : M.D P := by unfold P StageLE; sets16410
  have h := M.induct (push n (push I (push R (push f (M.env s))))) P form ?_ ?_ n nw
  obtain ⟨k,kw,sk,kk⟩ := h (.inl rfl)
  exact ⟨k,kw,sk,fun i ii => kk _ _ ii (fm.2 _ ii).2⟩
  · intro _
    exact ⟨s,si,D.reflexive _ si,fun i _ h _ => (M.laws.empty_spec i h).elim⟩
  · intro j jw ih le
    change StageLE M (M.succ j) n at le
    have jn : M.mem j n := le.elim (fun eq => eq ▸ at_top _ _)
      (fun lt => (ord_mem M.omega_ord nw).1 _ lt _ (at_top _ _))
    obtain ⟨k,kw,sk,kk⟩ := ih (show StageLE M j n from .inr jn)
    obtain ⟨l,lw,kl,fl⟩ := D.directed _ _ kw (fm.2 _ jn).1
    refine ⟨l,lw,D.transitive _ _ _ sk kl,?_⟩
    intro i a ii ia
    change M.mem i (M.succ j) at ii
    rcases (M.mem_succ _ _).mp ii with old|rfl
    · exact D.transitive _ _ _ (kk _ _ old ia) kl
    · exact (map_at fm ia) ▸ fl

end IU13B2.Dyadic.InternalTree.Loom
