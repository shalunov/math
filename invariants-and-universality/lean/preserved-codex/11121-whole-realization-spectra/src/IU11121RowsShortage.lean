import IU11121RowsOverlap
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem part_probability (pr : Probability V.toSets p d ρ) (cf : ChargeE V d f)
    (ct : ContinuousFromBelow V d f) (eq : qty V f p = qty V ρ p) :
    Probability V.toSets p d f := by
  have al := sigma_field pr.1
  have h := congrArg Amount.val eq
  rw [qty_val cf.1 al.2.1,qty_val (probability_charge pr).1 al.2.1] at h
  refine ⟨pr.1,⟨_,cf.1⟩,fun _ m => (bank _ _).mp (cf.1.2 _ m).1,
    (qty_zero cf.1 (inE al)).mp (charge_zero al cf),h.symm ▸ pr.2.2.2.2.1,?_,?_⟩
  · intro a u t ma mu dis un
    rw [← qty_val cf.1 ma,← qty_val cf.1 mu,← qty_val cf.1 (al.2.2.2 _ _ _ ma mu un)]
    exact (amount_read _ _ _).mpr (cf.2 _ _ _ ma mu dis un)
  intro g a mg inc un q
  refine ⟨ct _ _ mg inc un q,?_⟩
  rintro ⟨n,mn,m⟩
  have ma := pr.1.2.2.2 _ _ mg un
  rw [← qty_val cf.1 ma]
  rw [← qty_val cf.1 (mg.2 _ mn).1] at m
  exact charge_le al cf ma (mg.2 _ mn).1 (fun _ l => (un _).mpr ⟨_,mn,l⟩) q m

theorem deficit_nonzero (law : Law V i b μ p d ρ) (se : Sigma V.toSets p e)
    (be : BaseField V b i e) (ed : V.sub e d) (pf : PartLaw V i d e ρ F f)
    (nog : ¬ ∃ ν, Graph V.toSets i b i p d μ F ν) (cj : ChargeE V e j)
    (sum : ∀ u, V.mem u e → qty V f u + qty V j u = qty V ρ u) :
    qty V j p ≠ 0 := by
  intro zero
  have al := sigma_field se
  have agrees (u) (m : V.mem u e) : qty V f u = qty V ρ u := by
    have v := sum u m
    rw [charge_under_zero al cj se.2.1 m (field_sub al m) zero,add_zero] at v
    exact v
  have pr := law.2.2.1
  refine nog ⟨_,part_probability pr pf.1 pf.2.1 (agrees _ se.2.1),?_,?_⟩
  · intro a ma
    obtain ⟨t,ct,eq⟩ := (plane_sides law).1 _ ma
    have mt := (be t).mpr ⟨a,ma,ct⟩
    have k := congrArg Amount.val (agrees _ mt)
    rw [qty_val pf.1.1 (ed _ mt),qty_val (probability_charge pr).1 (ed _ mt)] at k
    exact ⟨t,ct,k.trans eq⟩
  exact fun _ m no => (qty_zero pf.1.1 m).mp (pf.2.2.2 _ m no)

theorem shortage (law : Law V i b μ p d ρ) (mf : V.Map F i i)
    (se : Sigma V.toSets p e) (be : BaseField V b i e) (ed : V.sub e d)
    (nog : ¬ ∃ ν, Graph V.toSets i b i p d μ F ν) :
    ∃ s, V.mem s e ∧ qty V ρ s ≠ 0 ∧
      ∀ g, PartLaw V i d e ρ F g → qty V g s = 0 := by
  have pr := law.2.2.1
  have cρ := probability_charge pr
  have al := sigma_field se
  obtain ⟨f,pf,top⟩ := largest_part_law pr.1 se ed cρ mf
  obtain ⟨θ,pθ,eq⟩ := base_probability pr se ed
  obtain ⟨r,cr,rf⟩ := restricted_charge se pr.1 ed pf.1
  obtain ⟨j,cj,rj⟩ := charge_minus al cr (probability_charge pθ)
    (fun a m => (rf a m).le.trans ((pf.2.2.1 a m).trans_eq (eq a m).symm))
  have sum (u) (m : V.mem u e) : qty V f u + qty V j u = qty V ρ u := by
    rw [← rf _ m,rj _ m,eq _ m]
  have nonzero := deficit_nonzero law se be ed pf nog cj sum
  have sub : BelowE V e j θ := fun _ m =>
    (le_add_of_nonneg_left (amount_nonneg _)).trans_eq (rj _ m)
  obtain ⟨s,ms,ps,over⟩ := overlap_set pθ cj sub nonzero
  refine ⟨s,ms,by rw [← eq _ ms];exact ps,?_⟩
  intro g pg
  by_contra big
  obtain ⟨a,ca,ag⟩ := restricted_charge se pr.1 ed pg.1
  obtain ⟨h,ch,hj,ha,ph⟩ := over a ca
    (fun _ m => (ag _ m).le.trans ((pg.2.2.1 _ m).trans_eq (eq _ m).symm))
    (by rw [ag _ ms];exact big)
  obtain ⟨t,ct,tg,te⟩ := dominated_extension al (sigma_field pr.1) ed pg.1 ch
    (fun _ m => (ha _ m).trans_eq (ag _ m))
  obtain ⟨w,cw,fw⟩ := charge_plus (sigma_field pr.1) pf.1 ct
  have tw := dominated_continuity pr.1 pg.1 pg.2.1 ct tg
  have pw : PartLaw V i d e ρ F w := by
    refine ⟨cw,continuous_charge_add pf.1 ct cw pf.2.1 tw fw pr.1,?_,?_⟩
    · intro u m
      rw [← fw _ (ed _ m),te _ m,← sum _ m]
      exact add_le_add_right (hj _ m) _
    intro u m no
    rw [← fw _ m,pf.2.2.2 _ m no,zero_add]
    exact le_antisymm ((tg _ m).trans_eq (pg.2.2.2 _ m no)) (amount_nonneg _)
  have l := top w pw (fun _ m => (le_add_of_nonneg_right (amount_nonneg _)).trans_eq (fw _ m))
    p pr.1.2.1
  rw [← fw p pr.1.2.1,te p se.2.1] at l
  exact ph (le_antisymm (le_of_add_le_add_left (l.trans_eq (add_zero _).symm)) (amount_nonneg _))

end
end IU11121.Spectra.FreshRows
