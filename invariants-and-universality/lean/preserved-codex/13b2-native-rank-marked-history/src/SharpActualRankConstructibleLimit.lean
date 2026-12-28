import SharpActualRankDefStep
import SharpMarkedCommonStage
import SharpConstructibleFormula
import RelayActualRankStageNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}} {κ H : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v
local notation "D" => M.app H κ

/-- The entire actual internal ordinal history of relative Def
below the rank cutoff has the same literal graph in the ambient
model, including the actual union at every internal limit. -/
theorem sharp_actual_rank_marked_history (Par a F : (V).obj)
    (old : relativeHistory V (sharpMarkedDefBase V Par) a F) :
    relativeHistory M (sharpMarkedDefBase M Par.val) a.val F.val := by
  obtain ⟨X,R,eq,m,rows⟩ := old
  refine ⟨X.val,R.val,congrArg Subtype.val eq,(RankSets.map_iff h v F X R).mp m,?_⟩
  intro b z f
  obtain ⟨br,zr⟩ :=
    sharp_actual_rank_ordered_components h v (sharp_actual_rank_member h v F f)
  let b' : (V).obj := ⟨b,br⟩
  let z' : (V).obj := ⟨z,zr⟩
  have rule := rows b' z' f
  constructor
  · intro j y jb bj jy
    let j' : (V).obj := ⟨j,sharp_actual_rank_member h v b' jb⟩
    let y' : (V).obj := ⟨y,RankSets.pair_range_in h v F jy⟩
    exact (sharp_actual_rank_marked_step h v Par y' z').mp (rule.1 j' y' jb (Subtype.ext bj) jy)
  · intro isLimit
    have innerLim : ¬ ∃ j : (V).obj, (V).mem j b' ∧ b' = (V).succ j := by
      rintro ⟨j,jb,bj⟩
      exact isLimit ⟨j.val,jb,congrArg Subtype.val bj⟩
    have union := rule.2 innerLim
    intro x
    constructor
    · intro xz
      let x' : (V).obj := ⟨x,sharp_actual_rank_member h v z' xz⟩
      obtain ⟨j,y,jb,jy,xy⟩ := (union x').mp xz
      exact ⟨j.val,y.val,jb,jy,xy⟩
    · rintro ⟨j,y,jb,jy,xy⟩
      let j' : (V).obj := ⟨j,sharp_actual_rank_member h v b' jb⟩
      let y' : (V).obj := ⟨y,RankSets.pair_range_in h v F jy⟩
      let x' : (V).obj := ⟨x,sharp_actual_rank_member h v y' xy⟩
      exact (union x').mpr ⟨j',y',jb,jy,xy⟩

private theorem sharpRankNoSelf (x : M.obj) : ¬ M.mem x x := by
  intro xx
  have e : M.mem x (M.singleton x) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  obtain ⟨z,ze,least⟩ := M.laws.foundation (M.singleton x) (nonempty_set e)
  obtain rfl := ((M.laws.pair_spec _ _ _).mp ze).elim id id
  exact least _ xx e

/-- Literal L[A] computed inside the actual Vκ is the actual
ambient Lκ[A] on the very same elements and the same mark. The
proof uses the concrete constructed histories, not elementarity
of rank inclusion or an assumed ordinal-restriction theorem. -/
theorem sharp_actual_rank_constructible_is_ambient_limit (Par x : (V).obj)
    (L : M.obj) (l : relativeLast M (sharpMarkedDefBase M Par.val) κ L) :
    sharpLiteralConstructible V Par x ↔ M.mem x.val L := by
  obtain ⟨J,j,Jtop⟩ := l
  have jKeep := j
  obtain ⟨S,_,e,mj,rj⟩ := j
  have no : ¬ ∃ b, M.mem b κ ∧ κ = M.succ b := by
    rintro ⟨b,hb,ex⟩
    have sk : M.mem (M.succ b) κ := inaccessible_succ_mem h hb
    rw [←ex] at sk
    exact sharpRankNoSelf κ sk
  have u := (rj _ _ Jtop).2 no x.val
  constructor
  · rintro ⟨a,Y,oa,⟨F,history,read⟩,xy⟩
    have o := (RankSets.ordinal_iff h v a).mp oa
    have ak := ordinal_in_actual_rank h.1.1 v (at_top _ _) o a.property
    have aS : M.mem a.val S := by rw [e]; exact (M.mem_succ _ _).mpr (.inl ak)
    have agreeing := sharp_marked_histories_overlap o h.1.1
      (sharp_actual_rank_marked_history h v Par a F history) jKeep _ _ _ read (mj.2 _ aS).2
    exact u.mpr ⟨a.val,M.app J a.val,ak,(mj.2 _ aS).2,agreeing ▸ xy⟩
  · intro xL
    obtain ⟨a,Y,ak,read,xy⟩ := u.mp xL
    let a' : (V).obj := ⟨a,v.ordinals h.1.1 (at_top _ _) _ ak⟩
    have o := ord_mem h.1.1 ak
    have oa := (RankSets.ordinal_iff h v a').mpr o
    obtain ⟨F,history⟩ := sharp_actual_marked_history_base V Par a' oa
    have historyKeep := history
    obtain ⟨A,_,e',mf,_⟩ := history
    have aA : (V).mem a' A := by rw [e']; exact ((V).mem_succ _ _).mpr (.inr rfl)
    let Z := (V).app F a'
    have atZ : (V).atPair F a' Z := (mf.2 _ aA).2
    have agreeing := sharp_marked_histories_overlap o h.1.1
      (sharp_actual_rank_marked_history h v Par a' F historyKeep) jKeep _ _ _ atZ read
    have xyZ : M.mem x.val Z.val := agreeing.symm ▸ xy
    exact ⟨a',Z,oa,⟨F,historyKeep,atZ⟩,xyZ⟩

end IU13B2.Dyadic.InternalTree.Loom
