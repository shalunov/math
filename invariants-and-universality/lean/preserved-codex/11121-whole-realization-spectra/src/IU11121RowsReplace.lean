import IU11121RowsDoubleLimit
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem bounded_probability (pr : Probability V.toSets i b μ) (cf : ChargeE V b f)
    (dom : TwiceBound V b f μ) (unit : qty V f i = qty V μ i) :
    Probability V.toSets i b f := by
  have al := sigma_field pr.1
  have m := (probability_charge pr).1
  have one := congrArg Amount.val unit
  rw [qty_val cf.1 al.2.1,qty_val m al.2.1] at one
  refine ⟨pr.1,⟨_,cf.1⟩,fun _ ma => (bank _ _).mp (cf.1.2 _ ma).1,?_,
    one.symm ▸ pr.2.2.2.2.1,?_,fun _ _ => bounded_continuous pr cf dom⟩
  · rw [← qty_val cf.1 (inE al),charge_zero al cf]
    rfl
  intro a u t ma mu dis un
  rw [← qty_val cf.1 ma,← qty_val cf.1 mu,← qty_val cf.1 (al.2.2.2 _ _ _ ma mu un)]
  exact (amount_read _ _ _).mpr (cf.2 _ _ _ ma mu dis un)

theorem qty_zero (m : V.Map f b (money V)) (ma : V.mem a b) :
    qty V f a = 0 ↔ V.app f a = V.empty :=
  ⟨fun h => (qty_val m ma).symm.trans (congrArg Amount.val h),
    fun h => amount_eq ((qty_val m ma).trans h)⟩

def BaseField (V : ZFCModel.{0}) (b i e : V.obj) :=
  ∀ t, V.mem t e ↔ ∃ a, V.mem a b ∧ ProdSet V.toSets a i t

theorem replace_graph (gn : Graph V.toSets i b i p d μ F ν) (se : Sigma V.toSets p e)
    (be : BaseField V b i e) (ed : V.sub e d) (cf : ChargeE V d f) (cg : ChargeE V d g)
    (lf : BelowE V d f ν) (lg : BelowE V d g ν)
    (same : ∀ u, V.mem u e → qty V f u = qty V g u) :
    ∃ h, Graph V.toSets i b i p d μ F h ∧ ∀ t, V.mem t d →
      qty V f t + qty V h t = qty V ν t + qty V g t := by
  have cn := probability_charge gn.1
  have al := sigma_field gn.1.1
  obtain ⟨u,cu,fu⟩ := charge_minus al cf cn lf
  obtain ⟨h,ch,uh⟩ := charge_plus al cu cg
  have eq (t) (mt : V.mem t d) : qty V f t + qty V h t = qty V ν t + qty V g t := by
    rw [← uh _ mt,← add_assoc,fu _ mt]
  have dom : TwiceBound V d h ν := by
    intro t mt
    exact (le_add_of_nonneg_left (amount_nonneg _)).trans
      ((eq t mt).le.trans (add_le_add_right (lg _ mt) _))
  have agrees (t) (mt : V.mem t e) : qty V h t = qty V ν t := by
    have l := eq _ (ed _ mt)
    rw [same t mt,add_comm (qty V ν t)] at l
    exact add_left_cancel l
  have ph := bounded_probability gn.1 ch dom (agrees p se.2.1)
  refine ⟨h,⟨ph,?_,?_⟩,eq⟩
  · intro a ma
    obtain ⟨t,pr,k⟩ := gn.2.1 _ ma
    have mt := (be t).mpr ⟨a,ma,pr⟩
    have v := congrArg Amount.val (agrees _ mt)
    rw [qty_val ch.1 (ed _ mt),qty_val cn.1 (ed _ mt)] at v
    exact ⟨_,pr,v.trans k⟩
  intro t mt miss
  have l := dom _ mt
  rw [(qty_zero cn.1 mt).mpr (gn.2.2 _ mt miss),add_zero] at l
  exact (qty_zero ch.1 mt).mp (le_antisymm l (amount_nonneg _))

end
end IU11121.Spectra.FreshRows
