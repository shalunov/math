import IU11121RowsHahn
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


def SortedRows (V : ZFCModel.{0}) (i L a : V.obj) :=
  ∀ x y z, V.mem x i → V.mem y i → V.mem z i → V.atPair L y z →
    V.atPair a x z → V.atPair a x y

def FullOrder (V : ZFCModel.{0}) (i L : V.obj) :=
  ∀ y z, V.mem y i → V.mem z i → V.atPair L y z ∨ V.atPair L z y

theorem slice_order (law : Law V i b μ p d ρ) (be : BaseField V b i e)
    (tot : FullOrder V i L) (ma : V.mem a d) (mt : V.mem t d)
    (sa : SortedRows V i L a) (st : SortedRows V i L t) :
    ∃ u, V.mem u e ∧ V.app ρ (meetE V (omitE V a t) (omitE V p u)) = V.empty ∧
      V.app ρ (meetE V (omitE V t a) u) = V.empty := by
  have alg := sigma_field law.2.2.1.1
  have sig := law.1.2.1.1
  have ma' := inO alg ma mt
  obtain ⟨s,ms,read⟩ := positive_sections law ma'
  obtain ⟨u,hu⟩ := V.cartesian s i
  have mu := law.2.1.2.2.1 _ ⟨_,_,ms,sig.2.1,hu⟩
  refine ⟨u,(be _).mpr ⟨_,ms,hu⟩,?_,?_⟩
  · apply slices_to_null law (inM alg ma' (inO alg alg.2.1 mu))
    refine ⟨_,sigma_empty sig,law.1.2.1.2.2.2.1,?_⟩
    intro x mx _
    by_cases h : V.mem x s
    · refine ⟨V.empty,fun y => iff_of_false (V.laws.empty_spec y) (fun m => ?_),
        law.1.2.1.2.2.2.1⟩
      exact ((onO _ _ _ _).mp ((onM _ _ _ _).mp m.2).2).2 ((prod_mem hu).mpr ⟨h,m.1⟩)
    obtain ⟨v,hv,zv⟩ := Classical.byContradiction (fun no => h ((read _).mpr ⟨mx,no⟩))
    refine ⟨v,fun y => ?_,zv⟩
    rw [hv,onM,onO V p u,prod_mem hu,prod_mem law.2.1.1]
    simp only [h,mx,true_and,false_and,not_false_eq_true,and_true]
    tauto
  have eq : meetE V (omitE V t a) u = V.empty := by
    apply V.laws.ext
    intro w
    refine iff_of_false (fun h => ?_) (V.laws.empty_spec _)
    obtain ⟨m,h'⟩ := (onM _ _ _ _).mp h
    obtain ⟨x,y,sx,my,rfl⟩ := (hu _).mp h'
    obtain ⟨mx,pos⟩ := (read _).mp sx
    obtain ⟨ty,ay⟩ := (onO _ _ _ _).mp m
    refine pos ⟨V.empty,fun z => iff_of_false (V.laws.empty_spec z) (fun k => ?_),
      law.1.2.1.2.2.2.1⟩
    obtain ⟨az,tz⟩ := (onO _ _ _ _).mp k.2
    rcases tot _ _ my k.1 with yz|zy
    · exact ay (sa _ _ _ mx my k.1 yz az)
    exact tz (st _ _ _ mx k.1 my zy ty)
  rw [eq]
  exact law.2.2.1.2.2.2.1

end
end IU11121.Spectra.FreshRows
