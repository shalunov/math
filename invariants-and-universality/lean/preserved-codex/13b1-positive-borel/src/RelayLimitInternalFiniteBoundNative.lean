import RelaySeedFactorElementaryNative
import RelayActualDirectedEventsNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem internally_finite_stage_image_bounded {n f : M.obj}
    (nw : M.mem n M.omega) (fm : M.Map f n M.omega) :
    ∃ k, M.mem k M.omega ∧ ∀ i, M.mem i n → StageLE M (M.app f i) k := by
  let P := fun q : Nat → M.obj =>
    StageLE M (q 0) (q 1) → ∃ k, M.mem k (q 2) ∧
      ∀ i a, M.mem i (q 0) → M.atPair (q 3) i a → StageLE M a k
  have form : M.D P := by unfold P StageLE; sets16410
  have h := M.induct (push n (push M.omega (M.env f))) P form ?_ ?_ n nw
  obtain ⟨k,kw,kk⟩ := h (.inl rfl)
  exact ⟨k,kw,fun i ii => kk _ _ ii (fm.2 _ ii).2⟩
  · intro _
    exact ⟨M.empty,M.laws.infinity.1.1,fun i _ h _ => (M.laws.empty_spec i h).elim⟩
  · intro j jw ih le
    change StageLE M (M.succ j) n at le
    have jn : M.mem j n := le.elim (fun eq => eq ▸ at_top _ _)
      (fun lt => (ord_mem M.omega_ord nw).1 _ lt _ (at_top _ _))
    obtain ⟨k,kw,kk⟩ := ih (show StageLE M j n from .inr jn)
    obtain ⟨l,lw,kl,fl⟩ := stages_have_join kw (fm.2 _ jn).1
    refine ⟨l,lw,?_⟩
    intro i a ii ia
    change M.mem i (M.succ j) at ii
    rcases (M.mem_succ _ _).mp ii with old|rfl
    · exact stageLE_trans lw (kk _ _ old ia) kl
    · exact (map_at fm ia) ▸ fl

theorem internal_finite_receiving_stage {n f i : M.obj}
    (nw : M.mem n M.omega) (fm : M.Map f n M.omega) (iw : M.mem i M.omega) :
    ∃ k, M.mem k M.omega ∧ StageLE M i k ∧ ∀ j, M.mem j n → StageLE M (M.app f j) k := by
  obtain ⟨a,aw,fit⟩ := internally_finite_stage_image_bounded nw fm
  obtain ⟨k,kw,ik,ak⟩ := stages_have_join iw aw
  exact ⟨k,kw,ik,fun j jj => stageLE_trans kw (fit _ jj) ak⟩

end IU13B2.Dyadic.InternalTree.Loom
