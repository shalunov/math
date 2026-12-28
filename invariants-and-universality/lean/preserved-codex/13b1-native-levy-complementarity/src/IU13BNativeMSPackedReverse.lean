import IU13BNativeMSPackedBranchReads
import IU13BNativeMSPackedWitnessIndices
import IU13BNativeMSCompleteFactorWell

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Skipped IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_packed_branch_excludes_complete_indexed_candidate
    {π l r z a K Key Hgt Edge Ω OldTree W B
      κ Q J Lg S O X PLabel Y FY N F FF T L FL P FP E α : M.obj}
    (grid : Grid M π) (inp : Inputs M π l r z a)
    (km : M.Map Key M.omega K) (wm : M.Map W M.omega M.omega)
    (bm : M.Map B M.omega M.omega)
    (winc : ∀ i, M.mem i M.omega → M.mem (M.app W i) (M.app W (M.succ i)))
    (witness : ∀ i, M.mem i M.omega → WitnessIndexRead M Key W z a i (M.app B i))
    (height_at : ∀ i, M.mem i M.omega → M.atPair Hgt (M.app B i) (M.app T i))
    (factor_at : ∀ i, M.mem i M.omega →
      M.atPair Edge (M.ordered (M.app B i) (M.app B (M.succ i))) (M.app E i))
    (tree : WeakPackedCode M π Key Hgt Edge Ω OldTree)
    (ym : M.Map Y M.omega FY) (pm : M.Map P M.omega FP)
    (fm : M.Map F M.omega FF) (lm : M.Map L M.omega FL)
    (sorted : ∀ i, M.mem i M.omega →
      SortedLabelStage M κ J (M.app Lg i) (M.app S i) (M.app O i)
        (M.app X i) (M.app Y i) (M.app PLabel i) (M.app N i))
    (p : ∀ i, M.mem i M.omega →
      OrdPowerPresentation M (M.app Y i) (M.app N i) α (M.app F i) (M.app T i) (M.app L i))
    (projection : StageProjection M Y P)
    (restrict : ∀ i b, M.mem i M.omega → M.mem b (M.app Y (M.succ i)) →
      M.sub (M.app (M.app P i) b) b)
    (factors : ∀ i, M.mem i M.omega →
      NativeOrdinalFactorRecord M (M.app Y (M.succ i)) (M.app T i)
        (M.app T (M.succ i)) (M.app L i) (M.app L (M.succ i)) (M.app P i) (M.app E i))
    (fil : ∀ i, M.mem i M.omega → PowerFilter M (M.app Y i) (M.app N i))
    (sc : ∀ i D, M.mem i M.omega → M.mem D (M.app N i) → M.sub D (M.app Y i))
    (complete : CountableLabelComplete M κ Q Y N) :
    ¬PackedGameBranch M Ω OldTree l r := by
  intro h
  obtain ⟨f,fr,checks⟩ := (weak_packed_rank_branch_iff tree).mp h
  obtain ⟨V,vm,vRead⟩ := internal_map_compose bm fr
  obtain ⟨bound,desc⟩ := packed_rank_branch_reads_active_comparisons fr checks
  have v i (iw : M.mem i M.omega) : M.mem (M.app V i) (M.app T i) := by
    have sw := M.laws.infinity.1.2 _ iw
    have ip : M.mem i (M.succ i) := (M.mem_succ _ _).mpr (.inr rfl)
    have on := actual_witness_index_active_and_earlier grid inp km wm iw sw ip (winc _ iw) witness
    rw [vRead _ iw]
    exact bound _ _ _ _ (bm.2 _ iw).1 (wm.2 _ iw).1 (km.2 _ (bm.2 _ iw).1).2 on.2.1
      (height_at _ iw)
  have d i (iw : M.mem i M.omega) :
      M.mem (M.app V (M.succ i)) (M.app (M.app E i) (M.app V i)) := by
    have sw := M.laws.infinity.1.2 _ iw
    have ip : M.mem i (M.succ i) := (M.mem_succ _ _).mpr (.inr rfl)
    have on := actual_witness_index_active_and_earlier grid inp km wm iw sw ip (winc _ iw) witness
    obtain ⟨a,read,e⟩ := desc _ _ _ _ _ _ _ _ (bm.2 _ iw).1 (bm.2 _ sw).1 (wm.2 _ iw).1 (wm.2 _ sw).1
      (km.2 _ (bm.2 _ iw).1).2 (km.2 _ (bm.2 _ sw).1).2 on.2.1 on.2.2 rfl (factor_at _ iw)
    rw [vRead _ iw,vRead _ sw,map_at (factors _ iw).1 read]
    exact e
  exact native_complete_tower_no_factor_descent ym pm fm lm vm sorted p projection restrict
    factors fil sc complete v d

end IU13B1.NativeProjection
