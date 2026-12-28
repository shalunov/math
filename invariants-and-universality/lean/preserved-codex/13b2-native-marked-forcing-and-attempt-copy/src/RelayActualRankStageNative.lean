import RelayActualOrdinalTraceNative
import UpperRankLowImage

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

theorem ordinal_outside_own_rank {θ H a : M.obj} (o : M.Ordinal θ) (h : levels M θ H)
    (aθ : M.mem a (M.succ θ)) : ¬ M.mem a (M.app H a) := by
  intro bad
  obtain ⟨D,dd⟩ := M.cut (M.succ θ) (M.env H)
    (fun q => ∃ A, M.atPair (q 1) (q 0) A ∧ M.mem (q 0) A) (by sets16410)
  change ∀ x, M.mem x D ↔ M.mem x (M.succ θ) ∧
    ∃ A, M.atPair H x A ∧ M.mem x A at dd
  obtain ⟨B,hm⟩ := h.1
  obtain ⟨b,bb,least⟩ := M.laws.foundation D
    (nonempty_set ((dd a).mpr ⟨aθ,_,(hm.2 _ aθ).2,bad⟩))
  obtain ⟨bθ,F,atF,bF⟩ := (dd _).mp bb
  rw [← map_at hm atF] at bF
  obtain ⟨c,cb,bc⟩ := (h.2 _ bθ _).mp bF
  have cθ := below_top (below_le o bθ cb)
  exact least _ cb ((dd _).mpr ⟨cθ,_,(hm.2 _ cθ).2,bc _ cb⟩)

theorem ordinal_in_actual_rank {θ H κ a : M.obj} (o : M.Ordinal θ) (h : levels M θ H)
    (κθ : M.mem κ (M.succ θ)) (oa : M.Ordinal a) (ar : M.mem a (M.app H κ)) :
    M.mem a κ := by
  obtain ⟨b,bκ,ab⟩ := (h.2 _ κθ _).mp ar
  have ob := ord_mem (ordinal_le o κθ) bκ
  have bθ := below_top (below_le o κθ bκ)
  rcases ord_compare oa ob with ba|lt
  · rcases ord_compare ob oa with ab'|lt
    · have eq : a = b := M.laws.ext _ _ (fun x => ⟨ab' x,ba x⟩)
      exact eq.symm ▸ bκ
    · exact (ordinal_outside_own_rank o h bθ (ab _ lt)).elim
  · exact (ordinal_le o κθ).1 _ bκ _ lt

private theorem stored_level_fragment {κ H δ : M.obj} (h : Inaccessible M κ)
    (v : levels M κ H) (di : M.mem δ κ) :
    ∃ F, levels M δ F ∧ M.mem F (M.app H κ) := by
  obtain ⟨F,lF⟩ := v.restrict h.1.1 di
  obtain ⟨B,mb⟩ := lF.1
  have sd := inaccessible_succ_mem h di
  let W := M.app H (M.succ δ)
  have wr : M.mem W (M.app H κ) :=
    (v.2 _ (at_top _ _) _).mpr ⟨M.succ δ,sd,fun _ x => x⟩
  have ds : M.mem (M.succ δ) (M.app H κ) := v.ordinals h.1.1 (at_top _ _) _ sd
  have fm : M.Map F (M.succ δ) W := ⟨mb.1,fun i hi => by
    refine ⟨?_,(mb.2 _ hi).2⟩
    rw [← v.agree lF h.1.1 (below_top di) hi]
    exact (v.2 _ (below_top sd) _).mpr ⟨i,hi,fun _ x => x⟩⟩
  exact ⟨F,lF,rank_map_mem h v ds wr fm⟩

theorem actual_rank_arrow_preserves {θ H κ η f x a : M.obj}
    (o : M.Ordinal θ) (h : levels M θ H) (ks : Inaccessible M κ)
    (κθ : M.mem κ θ) (ηθ : M.mem η θ)
    (el : Elementary M (M.app H κ) (M.app H η) f)
    (xx : M.mem x (M.app H κ))
    (aκ : M.mem a κ) (r : FirstLevel M H x a) :
    M.mem (M.app f a) η ∧ M.mem (M.app f a) θ ∧
      FirstLevel M H (M.app f x) (M.app f a) := by
  have ax := h.ordinals o (below_top κθ) _ aκ
  have tn := h.trans o (below_top ηθ)
  have jaη := ordinal_in_actual_rank o h (below_top ηθ)
    (el.map_ordinal tn ax (ord_mem ks.1.1 aκ)) (el.1.2 _ ax).1
  have jaθ := o.1 _ ηθ _ jaη
  have dk := inaccessible_succ_mem ks aκ
  obtain ⟨Hk,hk⟩ := h.restrict o κθ
  have rankEq := h.agree hk o (below_top κθ) (at_top _ _)
  obtain ⟨F,fl,ff⟩ := stored_level_fragment ks hk dk
  rw [← rankEq] at ff
  refine ⟨jaη,jaθ, actual_first_level_arrow el (h.trans o (below_top κθ)) tn xx ax ff
    (h.ordinals o (below_top κθ) _ dk) o h fl (o.1 _ κθ _ dk) (at_top _ _) jaθ ?_ r⟩
  exact fun y yy => h.mono o (below_top ηθ) jaη _ yy

end IU13B2.Dyadic.InternalTree.Loom
