import UpperRankCollapseFixes
import IU13BEmbImage

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H N j a w : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
include h v

private theorem actual_ambient_fragment {d : M.obj} (di : M.mem d κ) :
    ∃ F, levels M d F ∧ M.mem F (M.app H κ) := by
  obtain ⟨F,lF⟩ := v.restrict h.1.1 di
  obtain ⟨B,mb⟩ := lF.1
  have sd := inaccessible_succ_mem h di
  let W := M.app H (M.succ d)
  have wr : M.mem W (M.app H κ) :=
    (v.2 _ (at_top _ _) _).mpr ⟨M.succ d,sd,fun _ x => x⟩
  have ds : M.mem (M.succ d) (M.app H κ) := v.ordinals h.1.1 (at_top _ _) _ sd
  have fm : M.Map F (M.succ d) W := ⟨mb.1,fun i hi => by
    have reads := (v.agree lF h.1.1 (below_top di) hi).symm
    refine ⟨?_,(mb.2 _ hi).2⟩
    rw [reads]
    exact (v.2 _ (below_top sd) _).mpr ⟨i,hi,fun _ x => x⟩⟩
  exact ⟨F,lF,rank_map_mem h v ds wr fm⟩

/-- If the original transitive embedding target contains the true old
lower rank V_w, then every old element of V_w belongs to the actual
image of the chosen higher source level V_a. This is the nonordinal
seed envelope needed by the bounded factor construction. -/
theorem actual_low_rank_inside_image
    (el : Elementary M (M.app H κ) N j) (tn : M.isTrans N)
    (aκ : M.mem a κ) (wa : M.mem w a) (covered : M.sub (M.app H w) N) :
    M.sub (M.app H w) (M.app j (M.app H a)) := by
  have oo := h.1.1
  have qκ := inaccessible_succ_mem h aκ
  obtain ⟨F,fL,fr⟩ := actual_ambient_fragment h v qκ
  have tx := v.trans oo (at_top _ _)
  have rq := v.ordinals oo (at_top _ _) _ qκ
  have ra := v.ordinals oo (at_top _ _) _ aκ
  have A : M.mem (M.app H a) (M.app H κ) :=
    (v.2 _ (at_top _ _) _).mpr ⟨a,aκ,fun _ x => x⟩
  have qa := ord_mem oo qκ
  have t := Emb.transfer_levels el tx tn rq fr fL qa
  have edge : M.atPair F a (M.app H a) := by
    obtain ⟨_,mf⟩ := fL.1
    have ia : M.mem a (M.succ (M.succ a)) := below_top (at_top _ _)
    rw [v.agree fL oo (below_top qκ) ia]
    exact (mf.2 _ ia).2
  have im := (el.transfer3 (graphIn_adm M 0 1 2 (by decide) (by decide) (by decide)) fr ra A).mp
    ((graphIn_iff tx fr ra A).mpr edge)
  have atImage := (graphIn_iff tn (el.1.2 _ fr).1 (el.1.2 _ ra).1 (el.1.2 _ A).1).mp im
  have ajq := (el.mem_iff ra rq).mpr (at_top _ _)
  have amin := el.ordinal_sub_image tx tn ra (ord_mem oo aκ)
  have wκ := oo.1 _ aκ _ wa
  have wq : M.mem w (M.succ a) := below_top wa
  intro x wx
  obtain ⟨b,bw,xb⟩ := (v.2 _ (below_top wκ) _).mp wx
  have ba := (ord_mem oo aκ).1 _ wa _ bw
  have sa := amin _ ba
  have row := el.image_levels_at oo qκ fL v tn fr wq covered bw
  exact ((t _ ajq).2 _ atImage _ (covered _ wx)).mpr ⟨b,sa,_,row,xb⟩

end IU13B2.Dyadic.InternalTree.Loom.RankSets
