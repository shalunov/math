import IU11121RowsSeparateLaws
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


theorem base_field (sig : Sigma V.toSets i b) (prod : Product V.toSets i b i b p d) :
    ∃ e, Sigma V.toSets p e ∧ BaseField V b i e ∧ V.sub e d := by
  obtain ⟨e,ev⟩ := V.cut d (push b (V.env i))
    (fun s => ∃ a, V.mem a (s 1) ∧ ProdSet V.toSets a (s 2) (s 0))
    (by unfold ProdSet;int16410)
  have be : BaseField V b i e := by
    intro t
    refine (ev t).trans (and_iff_right_of_imp ?_)
    rintro ⟨a,ma,ca⟩
    exact prod.2.2.1 _ ⟨a,i,ma,sig.2.1,ca⟩
  have ed : V.sub e d := fun _ m => ((ev _).mp m).1
  refine ⟨e,⟨fun _ m => prod.2.1.1 _ (ed _ m),(be _).mpr ⟨_,sig.2.1,prod.1⟩,?_,?_⟩,be,ed⟩
  · intro s t r ms mt dif
    obtain ⟨a,ma,ca⟩ := (be _).mp ms
    obtain ⟨u,mu,cu⟩ := (be _).mp mt
    refine (be _).mpr ⟨_,inO (sigma_field sig) ma mu,fun z => ?_⟩
    rw [dif]
    constructor
    · rintro ⟨m,no⟩
      obtain ⟨x,y,mx,my,rfl⟩ := (ca _).mp m
      exact ⟨x,y,(onO _ _ _ _).mpr ⟨mx,fun h => no ((prod_mem cu).mpr ⟨h,my⟩)⟩,my,rfl⟩
    rintro ⟨x,y,mx,my,rfl⟩
    rw [onO] at mx
    exact ⟨(prod_mem ca).mpr ⟨mx.1,my⟩,fun h => mx.2 ((prod_mem cu).mp h).1⟩
  intro f a mf un
  obtain ⟨r,hr⟩ := V.relate V.omega b (push f (V.env i))
    (fun s => ∃ t, V.atPair (s 2) (s 0) t ∧ ProdSet V.toSets (s 1) (s 3) t)
    (by unfold ProdSet;int16410)
  obtain ⟨g,mg,read⟩ := select hr (by
    intro n mn
    obtain ⟨t,mt,c⟩ := (be _).mp (mf.2 _ mn).1
    exact ⟨_,mt,_,(mf.2 _ mn).2,c⟩)
  have c (n) (mn : V.mem n V.omega) : ProdSet V.toSets (V.app g n) i (V.app f n) := by
    obtain ⟨t,h,k⟩ := read _ mn
    change V.atPair f n t at h
    rw [map_at mf h]
    exact k
  obtain ⟨s,ms,us⟩ := union_event sig mg
  refine (be _).mpr ⟨_,ms,fun z => ?_⟩
  rw [un]
  constructor
  · rintro ⟨n,mn,m⟩
    obtain ⟨x,y,mx,my,rfl⟩ := (c n mn _).mp m
    exact ⟨x,y,(us _).mpr ⟨_,mn,mx⟩,my,rfl⟩
  rintro ⟨x,y,mx,my,rfl⟩
  obtain ⟨n,mn,h⟩ := (us _).mp mx
  exact ⟨_,mn,(prod_mem (c _ mn)).mpr ⟨h,my⟩⟩

end
end IU11121.Spectra.FreshRows
