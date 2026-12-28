import IU13BNativeMSCandidateStage

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

def AllEarlierWindows (M : ZFCModel.{0}) (H j n : M.obj) :=
  ∀ k, M.mem k j ∨ k = j → ∃ v, M.atPair H k v ∧ M.sub v n

theorem all_earlier_raw_windows_bounded {H j : M.obj}
    (hm : M.Map H M.omega M.omega) (jw : M.mem j M.omega) :
    ∃ n, M.mem n M.omega ∧ M.mem j n ∧ AllEarlierWindows M H j n := by
  have sw : M.mem (M.succ j) M.omega := M.laws.infinity.1.2 _ jw
  obtain ⟨F,fm,sub⟩ := restrict_map hm (M.omega_ord.1 _ sw)
  obtain ⟨x,xw,largest⟩ := finite_word_max_below M.omega_ord ⟨_,M.laws.infinity.1.1⟩ _ sw _ fm
  have common (a b : M.obj) (aw : M.mem a M.omega) (bw : M.mem b M.omega) :
      ∃ n, M.mem n M.omega ∧ M.mem a n ∧ M.mem b n := by
    rcases M.omega_ord.2.2 _ _ aw bw with rfl | lt | gt
    · exact ⟨_,M.laws.infinity.1.2 _ aw,(M.mem_succ _ _).mpr (.inr rfl),(M.mem_succ _ _).mpr (.inr rfl)⟩
    · exact ⟨_,M.laws.infinity.1.2 _ bw,(M.mem_succ _ _).mpr (.inl lt),(M.mem_succ _ _).mpr (.inr rfl)⟩
    · exact ⟨_,M.laws.infinity.1.2 _ aw,(M.mem_succ _ _).mpr (.inr rfl),(M.mem_succ _ _).mpr (.inl gt)⟩
  obtain ⟨n,nw,jn,xn⟩ := common _ _ jw xw
  refine ⟨n,nw,jn,fun k kj => ?_⟩
  have kn := (M.mem_succ j k).mpr kj
  have v := fm.2 _ kn
  have t := largest _ kn
  have vn : M.mem (M.app F k) n := t.elim (fun e => e.symm ▸ xn)
    (fun lt => M.omega_ord.2.1 _ nw _ xn _ lt)
  exact ⟨_,sub _ v.2,M.omega_ord.2.1 _ nw _ vn⟩

theorem candidate_good_stage_includes_every_earlier_window {π H l r z a j : M.obj}
    (grid : Grid M π) (hm : M.Map H M.omega M.omega)
    (jw : M.mem j M.omega) (w : Inputs M π l r z a) :
    ∃ n z₀ a₀, WeakCandidateStage M π H l r M.omega j n z₀ a₀ ∧
      AllEarlierWindows M H j n ∧ same M n z z₀ ∧ same M n a a₀ := by
  obtain ⟨n,nw,jn,all⟩ := all_earlier_raw_windows_bounded hm jw
  obtain ⟨v,hv,vn⟩ := all _ (.inr rfl)
  obtain ⟨z₀,a₀,stage,zExact,aExact⟩ := actual_witness_has_arbitrarily_deep_stage
    grid hm w jw nw (M.omega_ord.2.1 _ nw _ jn) ((map_at hm hv).symm ▸ vn)
  exact ⟨n,z₀,a₀,stage,all,zExact,aExact⟩

end IU13B1.NativeProjection
