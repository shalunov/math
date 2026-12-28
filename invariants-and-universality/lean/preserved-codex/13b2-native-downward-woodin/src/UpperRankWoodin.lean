import UpperRankMountedStrength

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

namespace IU13B2.Dyadic.InternalTree.Loom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H δ : M.obj}
variable (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v

/-- The genuine original Woodin property holds in the literal actual
inaccessible rank submodel. The whole original internally finite
elementarity and signed-strength quantifiers are preserved, with no
hypothesis of external well-foundedness or transitivity. -/
theorem woodin_in_actual_rank (δκ : M.mem δ κ) (wood : Woodin M δ) :
    Woodin V (⟨δ,v.ordinals h.1.1 (at_top _ _) _ δκ⟩ : (V).obj) := by
  let d : (V).obj := ⟨δ,v.ordinals h.1.1 (at_top _ _) _ δκ⟩
  obtain ⟨id,W,lv,original⟩ := wood
  obtain ⟨D,lD,read⟩ := rank_levels_down h v d δκ
  have fields : ((V).app D d).val = M.app W δ :=
    (read _ (at_top _ _)).trans (v.agree lv h.1.1 (below_top δκ) (at_top _ _))
  have tx := v.trans h.1.1 (at_top _ _)
  refine ⟨inaccessible_in_rank h v d id,D,lD,?_⟩
  intro A sub
  have pure : M.sub A.val (M.app W δ) := by
    have s : M.sub A.val ((V).app D d).val :=
      (RankSets.sub_iff h v A ((V).app D d)).mp sub
    rwa [fields] at s
  obtain ⟨c,cd,card,ωc,strong⟩ := original _ pure
  let q : (V).obj := ⟨c,tx _ d.property _ cd⟩
  refine ⟨q,cd,(RankSets.card_iff h v q).mpr card,ωc,?_⟩
  intro l cl ld
  refine RankSets.rank_strength_from_ambient h v d A q l δκ id cd ωc cl ld ?_ strong
  intro W' lv'
  have same := lv.agree lv' id.1.1 (at_top _ _) (at_top _ _)
  rwa [same] at pure

include h v in
/-- Countable ambient models give the actual countable rank model; no
external well-foundedness is added to the original internal hypotheses. -/
theorem countable_rank_woodin [Countable M.obj] (δκ : M.mem δ κ) (wood : Woodin M δ) :
    ∃ E : ZFCModel.{0}, Countable E.obj ∧ ∃ d, Woodin E d := by
  let d : (V).obj := ⟨δ,v.ordinals h.1.1 (at_top _ _) _ δκ⟩
  have ij : Function.Injective (fun x : (V).obj => x.val) := Subtype.val_injective
  have c : Countable (V).obj := ij.countable
  exact ⟨V,c,d,woodin_in_actual_rank h v δκ wood⟩

end IU13B2.Dyadic.InternalTree.Loom
