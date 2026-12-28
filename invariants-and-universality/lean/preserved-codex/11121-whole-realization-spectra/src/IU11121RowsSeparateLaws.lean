import IU11121RowsTwoSided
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


theorem separate_charges (pr : Probability V.toSets p e μ) (cf : ChargeE V e f) (cg : ChargeE V e g)
    (df : TwiceBound V e f μ) (dg : TwiceBound V e g μ) (small : SmallBoth V p e f g) :
    ∃ u, V.mem u e ∧ qty V f (omitE V p u) = 0 ∧ qty V g u = 0 := by
  have al := sigma_field pr.1
  obtain ⟨S,cs⟩ := V.cut e (push g (V.env V.empty))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  have read (a) : V.mem a S ↔ V.mem a e ∧ qty V g a = 0 := by
    refine (cs a).trans (and_congr_right fun ma => ?_)
    change V.atPair g a V.empty ↔ _
    rw [qty_zero cg.1 ma]
    exact ⟨map_at cg.1,fun h => h ▸ (cg.1.2 _ ma).2⟩
  have init := (read _).mpr ⟨inE al,charge_zero al cg⟩
  obtain ⟨F,a,mF,inc,un,all,zero⟩ := exhaust_sequence pr.1 cf
    (fun _ m => ((read _).mp m).1) init (by
      intro u q mu pq
      obtain ⟨me,z⟩ := (read _).mp mu
      obtain ⟨r,pr',no⟩ := ratio_below pq
      obtain ⟨d,md,lf,lg⟩ := half_separate pr cf cg df small _ pr'
      have eq : omitE V p (omitE V p d) = d := V.laws.ext _ _ fun x =>
        (onO _ _ _ _).trans (double_diff (field_sub al md) (onO _ _ _) x).symm
      have m := inO al al.2.1 md
      obtain ⟨l,k⟩ := grow_control pr.1 cg cf me m
      rw [eq] at k
      rw [z,lg,add_zero] at l
      exact ⟨_,(read _).mpr ⟨inJ al me m,le_antisymm l (amount_nonneg _)⟩,
        fun _ h => (onJ _ _ _ _).mpr (.inl h),fun h => no ((k.trans lf) _ h)⟩)
  exact ⟨a,pr.1.2.2.2 _ _ mF un,zero,le_antisymm
    (bounded_limit pr cg dg mF inc un (fun _ m => ((read _).mp (all _ m)).2.le)) (amount_nonneg _)⟩

theorem minor_zeros (sig : Sigma V.toSets p e)
    (m : MinorE V e f g h) (zero : qty V h p = 0) : SmallBoth V p e f g := by
  intro z pos
  by_contra bad
  have bound : z ≤ qty V h p := by
    apply (m.2 p sig.2.1).2
    rintro _ ⟨u,mu,rfl⟩
    have eq : meetE V p u = u := V.laws.ext _ _ fun x =>
      (onM _ _ _ _).trans (and_iff_right_of_imp (event_subset sig mu x))
    unfold tariff
    rw [eq]
    exact le_of_not_gt fun l => bad ⟨_,mu,
      (le_add_of_nonneg_right (amount_nonneg _)).trans_lt l,
      (le_add_of_nonneg_left (amount_nonneg _)).trans_lt l⟩
  exact pos.not_ge (bound.trans_eq zero)

theorem base_probability (pr : Probability V.toSets p d ν) (sig : Sigma V.toSets p e)
    (sub : V.sub e d) : ∃ μ, Probability V.toSets p e μ ∧
      ∀ a, V.mem a e → qty V μ a = qty V ν a := by
  have cn := probability_charge pr
  obtain ⟨μ,mμ,ev⟩ := restrict_map cn.1 sub
  have m (a) (ma : V.mem a e) : qty V μ a = qty V ν a := by
    apply amount_eq
    rw [qty_val mμ ma,qty_val cn.1 (sub _ ma),ev _ ma]
  refine ⟨μ,⟨sig,⟨_,mμ⟩,fun _ ma => (bank _ _).mp (mμ.2 _ ma).1,
    (ev _ (sigma_empty sig)).trans pr.2.2.2.1,?_,?_,?_⟩,m⟩
  · rw [ev _ sig.2.1]
    exact pr.2.2.2.2.1
  · intro a u t ma mu dis un
    rw [ev _ ma,ev _ mu,ev _ (sigma_cup sig ma mu un)]
    exact pr.2.2.2.2.2.1 _ _ _ (sub _ ma) (sub _ mu) dis un
  intro f a mf inc un q
  have m' : V.Map f V.omega d := ⟨mf.1,fun _ t => ⟨sub _ (mf.2 _ t).1,(mf.2 _ t).2⟩⟩
  rw [ev _ (sig.2.2.2 _ _ mf un),pr.2.2.2.2.2.2 f a m' inc un q]
  refine exists_congr fun n => and_congr_right fun mn => ?_
  rw [ev _ (mf.2 _ mn).1]

theorem extreme_separator (ex : Extreme V.toSets d (Graph V.toSets i b i p d μ F) ν)
    (se : Sigma V.toSets p e) (be : BaseField V b i e) (ed : V.sub e d)
    (ma : V.mem a d) (mt : V.mem t d) (dis : Disjoint V.toSets a t) :
    ∃ u, V.mem u e ∧ V.app ν (meetE V (omitE V p u) a) = V.empty ∧
      V.app ν (meetE V u t) = V.empty := by
  have pr := ex.1.1
  have al := sigma_field se
  have sd := sigma_field pr.1
  have cn := probability_charge pr
  obtain ⟨η,pη,ev⟩ := base_probability pr se ed
  have cut (x) (mx : V.mem x d) :
      ∃ f, ChargeE V e f ∧ TwiceBound V e f η ∧
        ∀ u, V.mem u e → qty V f u = qty V ν (meetE V u x) := by
    obtain ⟨f,cf,read⟩ := charge_on al sd ed cn mx
    refine ⟨_,cf,?_,read⟩
    intro u mu
    rw [read _ mu,ev _ mu]
    exact (charge_le sd cn (ed _ mu) (inM sd (ed _ mu) mx)
      (fun _ m => ((onM _ _ _ _).mp m).1)).trans (le_add_of_nonneg_right (amount_nonneg _))
  obtain ⟨f,cf,df,rf⟩ := cut _ ma
  obtain ⟨g,cg,dg,rg⟩ := cut _ mt
  obtain ⟨h,mh⟩ := minor_map al cf cg
  have z := project_minor ex se be ed ma mt dis (minor_charge al cf cg mh)
    (fun _ m => (minor_monotone al cf cg mh m).1.trans_eq (rf _ m))
    (fun _ m => (minor_monotone al cf cg mh m).2.trans_eq (rg _ m))
  obtain ⟨u,mu,l,r⟩ := separate_charges pη cf cg df dg (minor_zeros se mh z)
  have m := inO al al.2.1 mu
  rw [rf _ m] at l
  rw [rg _ mu] at r
  exact ⟨u,mu,(qty_zero cn.1 (inM sd (ed _ m) ma)).mp l,
    (qty_zero cn.1 (inM sd (ed _ mu) mt)).mp r⟩

end
end IU11121.Spectra.FreshRows
