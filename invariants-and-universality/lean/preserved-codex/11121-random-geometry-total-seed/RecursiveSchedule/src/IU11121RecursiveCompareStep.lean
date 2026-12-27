import IU11121RecursiveComparePart
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}
variable {z₁ : W.obj} {z₂ : W'.obj}
variable {b₁ μ₁ p₁ d₁ ρ₁ r₁ T₁ U₁ s₁ f₁ e₁ : W.obj}
         {b₂ μ₂ p₂ d₂ ρ₂ r₂ T₂ s₂ f₂ e₂ : W'.obj}

theorem continuity_match (sq : ProdSet V.toSets V.omega V.omega Q)
    (pr : Probability W.toSets p₁ d₁ ρ₁) (pr' : Probability W'.toSets p₂ d₂ ρ₂)
    (he : W.mem e₁ d₁) (he' : W'.mem e₂ d₂)
    (mf : W.Map f₁ W.omega d₁) (mf' : W'.Map f₂ W'.omega d₂)
    (inc : Inc W.toSets f₁) (inc' : Inc W'.toSets f₂)
    (un : UnionSeq W.toSets f₁ e₁) (un' : UnionSeq W'.toSets f₂ e₂)
    (test : ∀ m, V.mem m V.omega →
      Matches R R' Q (W.app ρ₁ (W.app f₁ (R.old m))) (W'.app ρ₂ (W'.app f₂ (R'.old m)))) :
    Matches R R' Q (W.app ρ₁ e₁) (W'.app ρ₂ e₂) := by
  refine ⟨cut_base sq (pr.2.2.1 _ he),cut_base sq (pr'.2.2.1 _ he'),?_⟩
  intro q
  rw [pr.2.2.2.2.2.2 _ _ mf inc un,pr'.2.2.2.2.2.2 _ _ mf' inc' un']
  constructor
  · rintro ⟨n,hn,x⟩
    obtain ⟨m,h,rfl⟩ := nat_old R hn
    exact ⟨_,(old_num R' _).mpr h,((test _ h).2.2 q).mp x⟩
  rintro ⟨n,hn,x⟩
  obtain ⟨m,h,rfl⟩ := nat_old R' hn
  exact ⟨_,(old_num R _).mpr h,((test _ h).2.2 q).mpr x⟩

variable (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (list : Lists V L) (jk : ProdSet V.toSets J Q K)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (ev : Evaluation W i₁ b₁ μ₁ p₁ d₁ ρ₁ A₁ B₁ C₁ r₁)
    (ev' : Evaluation W' i₂ b₂ μ₂ p₂ d₂ ρ₂ A₂ B₂ C₂ r₂)
    (rc : Records W i₁ d₁ ρ₁ A₁ B₁ r₁ (R.old L) T₁)
    (rc' : Records W' i₂ d₂ ρ₂ A₂ B₂ r₂ (R'.old L) T₂)
    (mt : Matches R R' K U₁ T₂)

include sp cs sq list jk eq ev ev' rc rc' mt

theorem step_compare (H n s t : W.obj) (_ : W.sub H W.omega)
    (good : Good W (R.old L) T₁ U₁ H) (hn : W.mem n W.omega)
    (edges : ∀ l, W.atPair C₁ n l → W.mem l H)
    (hs : W.mem s (R.old L)) (ht : W.mem t (R.old L)) (sub : W.sub s H) :
    Same W T₁ U₁ (W.adjoin s n) t := by
  obtain ⟨n,mn,rfl⟩ := nat_old R hn
  obtain ⟨s,ms,rfl⟩ := (R.membership _ _).mp hs
  obtain ⟨t,mt',rfl⟩ := (R.membership _ _).mp ht
  have hs' := (lift_mem R' _ _).mpr ms
  have ht' := (lift_mem R' _ _).mpr mt'
  have hn' := (old_num R' _).mpr mn
  obtain ⟨a,ha,pa,ra⟩ := rc _ _ hs ht
  obtain ⟨a',ha',pa',ra'⟩ := rc' _ _ hs' ht'
  have pr := ev.law.2.2.1
  have pr' := ev'.law.2.2.1
  have ma := (align mt ra ra' sq jk (pr.2.2.1 _ ha) (pr'.2.2.1 _ ha')).mp
    (good _ _ hs ht sub)
  obtain ⟨e,he,pe,re⟩ := rc _ _ ((list.lift R).adjoin hs hn) ht
  obtain ⟨e',he',pe',re'⟩ := rc' _ _ ((list.lift R').adjoin hs' hn') ht'
  obtain ⟨f,mf,inc,un,part⟩ := expansions ev (list.lift R) hs ht hn ha pa he pe
  obtain ⟨f',mf',inc',un',part'⟩ := expansions ev' (list.lift R') hs' ht' hn' ha' pa' he' pe'
  rw [← lift_adjoin R] at re ⊢
  rw [← lift_adjoin R'] at re'
  refine (align mt re re' sq jk (pr.2.2.1 _ he) (pr'.2.2.1 _ he')).mpr
    (continuity_match sq pr pr' he he' mf mf' inc inc' un un' ?_)
  intro m hm
  have h := (old_num R _).mpr hm
  have h' := (old_num R' _).mpr hm
  obtain ⟨_,_,hu,hv,up,pv,add⟩ := part _ h
  obtain ⟨_,_,hu',hv',up',pv',add'⟩ := part' _ h'
  exact part_compare sp cs sq list jk eq ev ev' rc rc' mt good mn mt' sub edges ma
    (mf.2 _ h).1 (mf'.2 _ h').1 hu hv up pv add hu' hv' up' pv' add' ha

end
end IU11121.Spectra.Recursive
