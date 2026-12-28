import IU11121RowsShortage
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


theorem max_miss (pr : Probability V.toSets p d ν) (mf : V.Map F i i) :
    ∃ u, V.mem u d ∧ ¬ Hit V.toSets i F u ∧
      ∀ a, V.mem a d → ¬ Hit V.toSets i F a →
        V.app ν (meetE V a (omitE V p u)) = V.empty := by
  obtain ⟨D,hD⟩ := V.cut d (push F (V.env i))
    (fun s => ¬ ∃ x y, V.mem x (s 2) ∧ V.atPair (s 1) x y ∧ V.atPair (s 0) x y)
    (by int16410)
  have read (a) : V.mem a D ↔ V.mem a d ∧ ¬ Hit V.toSets i F a := by
    refine (hD _).trans (and_congr Iff.rfl (not_congr ?_))
    constructor
    · rintro ⟨x,y,mx,xy,h⟩
      change V.atPair F x y at xy
      exact ⟨_,mx,by rw [map_at mf xy];exact h⟩
    rintro ⟨x,mx,h⟩
    exact ⟨_,_,mx,(mf.2 _ mx).2,h⟩
  have sub : V.sub D d := fun _ m => ((read _).mp m).1
  have cl : UnionClosed V d D := by
    refine ⟨sub,(read _).mpr ⟨sigma_empty pr.1,?_⟩,?_⟩
    · exact fun ⟨_,_,h⟩ => V.laws.empty_spec _ h
    intro g a mg un
    refine (read _).mpr ⟨pr.1.2.2.2 _ _ (codomain mg sub) un,?_⟩
    rintro ⟨x,mx,m⟩
    obtain ⟨n,mn,h⟩ := (un _).mp m
    exact ((read _).mp (mg.2 _ mn).1).2 ⟨_,mx,h⟩
  obtain ⟨u,mu,top⟩ := maximal_event pr cl
  have al := sigma_field pr.1
  refine ⟨u,sub _ mu,((read _).mp mu).2,fun a ma no => maximal_off pr cl mu top ?_ ?_⟩
  · exact (read _).mpr ⟨inM al ma (inO al al.2.1 (sub _ mu)),
      fun ⟨x,mx,m⟩ => no ⟨x,mx,((onM _ _ _ _).mp m).1⟩⟩
  exact fun _ m => ((onO _ _ _ _).mp ((onM _ _ _ _).mp m).2).2

theorem no_law_patch (law : Law V i b μ p d ρ) (mf : V.Map F i i)
    (nog : ¬ ∃ ν, Graph V.toSets i b i p d μ F ν) :
    ∃ s, V.mem s b ∧ V.app μ s ≠ V.empty ∧
      ∀ ν, Probability V.toSets p d ν → FirstMarginal V.toSets b i μ ν →
        ∃ a, V.mem a d ∧ V.app ν a = V.empty ∧ ∀ x, V.mem x s → V.atPair a x (V.app F x) := by
  have sig := law.1.2.1.1
  have prod := law.2.1
  have sd := prod.2.1
  have al := sigma_field sd
  obtain ⟨e,se,be,ed⟩ := base_field sig prod
  obtain ⟨t,mt,pos,blocked⟩ := shortage law mf se be ed nog
  obtain ⟨s,ms,ct⟩ := (be _).mp mt
  have marginal (η) (m : FirstMarginal V.toSets b i μ η) (u x)
      (mx : V.mem x b) (cx : ProdSet V.toSets x i u) : V.app η u = V.app μ x := by
    obtain ⟨v,cv,eq⟩ := m _ mx
    have e' := V.laws.ext u v fun z => (cx z).trans (cv z).symm
    exact e'.symm ▸ eq
  have cρ := probability_charge law.2.2.1
  refine ⟨s,ms,fun z => pos ((qty_zero cρ.1 (ed _ mt)).mpr
    ((marginal _ (plane_sides law).1 _ _ ms ct).trans z)),?_⟩
  intro ν pr mar
  obtain ⟨u,mu,no,zero⟩ := max_miss pr mf
  have cn := probability_charge pr
  have mo := inO al al.2.1 mu
  obtain ⟨g,cg,eq⟩ := charge_on al al (fun _ m => m) cn mo
  have le : BelowE V d g ν := fun a ma =>
    (eq _ ma).le.trans (charge_le al cn ma (inM al ma mo) (fun _ h => ((onM _ _ _ _).mp h).1))
  have pg : PartLaw V i d e ρ F g := by
    refine ⟨cg,dominated_continuity sd cn (fun _ _ m h r q =>
      (pr.2.2.2.2.2.2 _ _ m h r q).mp) cg le,?_,?_⟩
    · intro a ma
      obtain ⟨v,mv,cv⟩ := (be a).mp ma
      refine (le _ (ed _ ma)).trans_eq (amount_eq ?_)
      rw [qty_val cn.1 (ed _ ma),qty_val cρ.1 (ed _ ma),marginal _ mar _ _ mv cv,
        marginal _ (plane_sides law).1 _ _ mv cv]
    intro a ma miss
    rw [eq _ ma]
    exact (qty_zero cn.1 (inM al ma mo)).mpr (zero _ ma miss)
  have m := inM al (ed _ mt) mo
  refine ⟨_,m,(qty_zero cn.1 m).mp ((eq _ (ed _ mt)).symm.trans (blocked _ pg)),?_⟩
  intro x mx
  have xi := event_subset sig ms x mx
  exact (onM _ _ _ _).mpr ⟨(prod_mem ct).mpr ⟨mx,(mf.2 _ xi).1⟩,(onO _ _ _ _).mpr
    ⟨(prod_mem prod.1).mpr ⟨xi,(mf.2 _ xi).1⟩,fun m' => no ⟨_,xi,m'⟩⟩⟩

end
end IU11121.Spectra.FreshRows
