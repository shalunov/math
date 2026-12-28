import IU11121RowsObstruction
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


def BlockedSampler (V : ZFCModel.{0}) (i b μ p d ρ F s : V.obj) :=
  V.mem s b ∧ V.app μ s ≠ V.empty ∧
  ∀ T, Meas V.toSets p d i b T →
    ∃ a, V.mem a d ∧ V.app ρ a = V.empty ∧
      ∀ x y, V.mem x s → V.mem y i → V.app T (V.ordered x y) = V.app F x → V.atPair a x y

theorem no_law_test (law : Law V i b μ p d ρ) (mf : V.Map F i i)
    (nog : ¬ ∃ ν, Graph V.toSets i b i p d μ F ν) :
    ∃ s, BlockedSampler V i b μ p d ρ F s := by
  obtain ⟨s,ms,pos,ev⟩ := no_law_patch law mf nog
  have sig := law.1.2.1.1
  have prod := law.2.1
  obtain ⟨f,me,read⟩ := first_map sig prod
  refine ⟨s,ms,pos,?_⟩
  intro T mt
  obtain ⟨g,mg,val⟩ := pair_map_meas prod.2.1 prod me mt
  obtain ⟨ν,pr,push⟩ := IU11122.push_probability law.2.2.1 prod.2.1 mg
  have mar : FirstMarginal V.toSets b i μ ν := by
    intro u mu
    obtain ⟨t,ct,eq⟩ := (plane_sides law).1 u mu
    have m := prod.2.2.1 t ⟨_,_,mu,sig.2.1,ct⟩
    refine ⟨t,ct,(push t t m m ?_).trans eq⟩
    intro w
    have sw := event_subset prod.2.1 m
    refine ⟨fun h => ⟨sw w h,?_⟩,?_⟩
    · obtain ⟨x,y,mx,my,rfl⟩ := (ct w).mp h
      have mw := sw _ h
      rw [val _ mw,prod_mem ct,read _ _ (event_subset sig mu _ mx) my]
      exact ⟨mx,(mt.1.2 _ mw).1⟩
    rintro ⟨mw,h⟩
    obtain ⟨x,y,mx,my,rfl⟩ := (prod.1 w).mp mw
    rw [val _ mw,prod_mem ct,read _ _ mx my] at h
    exact (prod_mem ct).mpr ⟨h.1,my⟩
  obtain ⟨a,ma,zero,cov⟩ := ev ν pr mar
  obtain ⟨v,mv,pv⟩ := mg.2 _ ma
  refine ⟨v,mv,(push _ _ ma mv pv).symm.trans zero,?_⟩
  intro x y mx my eq
  have xi := event_subset sig ms x mx
  have mp := (prod_mem prod.1).mpr ⟨xi,my⟩
  refine (pv _).mpr ⟨mp,?_⟩
  rw [val _ mp,read _ _ xi my,eq]
  exact cov _ mx

end
end IU11121.Spectra.FreshRows
