import IU11121RowsPlaneUnique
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


def SampleJoint (V : ZFCModel.{0}) (i b p d ρ ν T h : V.obj) :=
  Meas V.toSets p d i b T ∧ Meas V.toSets p d p d h ∧
    (∀ x u, V.mem x i → V.mem u i →
      V.app h (V.ordered x u) = V.ordered x (V.app T (V.ordered x u))) ∧
    IU11122.PushLaw V p d ρ d h ν

theorem joint_sampler (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (mar : FirstMarginal V.toSets b i μ ν) :
    ∃ T h C f, SampleJoint V i b p d ρ ν T h ∧ V.mem C d ∧
      V.app ρ (omitE V p C) = V.empty ∧ V.Map f (V.app μ i) d ∧
      (∀ q, V.mem q (V.app μ i) → LowerSide V i (V.app f q)) ∧
      (∀ z, V.mem z C → LegalValue V (V.app μ i) f z (V.app T z)) ∧
      ∀ z y, V.mem z p → V.mem y i → LegalValue V (V.app μ i) f z y → V.app T z = y := by
  have sig := law.1.2.1.1
  have prod := law.2.1
  have al := sigma_field pr.1
  obtain ⟨e,se,be,ed⟩ := base_field sig prod
  obtain ⟨f,g,ro⟩ := ray_roster law pr mar be se ed (V.app μ i)
  obtain ⟨T,C,mT,mC,good,val,read⟩ := decode_roster law.1 pr.1 ro.1
  have zC := roster_exception law pr be se ed (common_base law pr mar be ed) ro mC good
  obtain ⟨k,mk,ek⟩ := first_map sig prod
  obtain ⟨h,mh,eh⟩ := pair_map_meas pr.1 prod mk mT
  have out (x u) (mx : V.mem x i) (mu : V.mem u i) :
      V.app h (V.ordered x u) = V.ordered x (V.app T (V.ordered x u)) := by
    rw [eh _ ((prod_mem prod.1).mpr ⟨mx,mu⟩),ek _ _ mx mu]
  obtain ⟨η,pη,mη,pushη⟩ := joint_push law.2.2.1 (plane_sides law).1 sig sig sig prod prod mh
    (fun x u mx mu => ⟨_,(mT.1.2 _ ((prod_mem prod.1).mpr ⟨mx,mu⟩)).1,out _ _ mx mu⟩)
  refine ⟨T,h,C,f,⟨mT,mh,out,?_⟩,mC,zC,ro.1,fun _ m => (ro.2.2 _ m).1,val,read⟩
  have eq : ∀ t, V.mem t d → V.app η t = V.app ν t := by
    apply unique_joint_bits law.1.1 prod pη pr mη mar
    intro a q w z ma rw' box
    obtain ⟨u,hu⟩ := V.cartesian a i
    have mu := (be u).mpr ⟨_,ma,hu⟩
    by_cases mq : V.mem q (V.app μ i)
    case neg =>
      have wi : w = i := by
        apply V.laws.ext
        intro y
        rw [rw']
        exact and_iff_left_of_imp fun my m => mq (((interval_full law.1.1 law.1.2.1 y).mp my).2.2.1 _ m)
      subst w
      obtain ⟨s,cs,es⟩ := mη _ ma
      obtain ⟨t,ct,et⟩ := mar _ ma
      rw [same_product_set box cs,es,same_product_set cs ct,et]
    have mf := (ro.1.2 _ mq).1
    have mg := (ro.2.1.2 _ mq).1
    have iden : z = meetE V u (V.app g q) := by
      apply V.laws.ext
      intro l
      rw [onM]
      constructor
      · intro m
        obtain ⟨x,y,mx,my,rfl⟩ := (box _).mp m
        obtain ⟨yi,no⟩ := (rw' _).mp my
        exact ⟨(prod_mem hu).mpr ⟨mx,yi⟩,(ray_member ro prod.1 mq _ _).mpr
          ⟨event_subset sig ma _ mx,yi,no⟩⟩
      rintro ⟨m,r⟩
      obtain ⟨x,y,mx,my,rfl⟩ := (hu _).mp m
      exact (prod_mem box).mpr ⟨mx,(rw' _).mpr ⟨my,((ray_member ro prod.1 mq _ _).mp r).2.2⟩⟩
    have mz : V.mem z d := iden.symm ▸ inM al (ed _ mu) mg
    obtain ⟨v,mv,pv⟩ := mh.2 _ mz
    have m := inM al (ed _ mu) mf
    have equal := congrArg Amount.val ((ro.2.2 _ mq).2.1 u mu)
    rw [qty_val (probability_charge law.2.2.1).1 m,
      qty_val (probability_charge pr).1 (inM al (ed _ mu) mg),← iden] at equal
    rw [pushη _ _ mz mv pv,← equal]
    apply equal_off law.2.2.1 mv m (inO al al.2.1 mC) zC
    intro l ml no
    have c : V.mem l C := Classical.byContradiction fun n => no ((onO _ _ _ _).mpr ⟨ml,n⟩)
    obtain ⟨x,y,mx,my,rfl⟩ := (prod.1 _).mp ml
    rw [pv,out _ _ mx my,prod_mem box,rw',onM,prod_mem hu,(legal_read ro.1).mp (val _ c)]
    have mt := (mT.1.2 _ ml).1
    tauto
  intro a t ma mt pre
  rw [← eq _ ma,pushη _ _ ma mt pre]

end
end IU11121.Spectra.FreshRows
