import IU11121RowsOuter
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


variable {a₁ i₁ b₁ μ₁ p₁ d₁ ρ₁ X₁ Y₁ U₁ S₁ T₁ F₁ α₁ : W.obj}

theorem outer_section (sep : SeparateRows R) (pair : Sampled R i₁ X₁ Y₁)
    (lawW : Law W i₁ b₁ μ₁ p₁ d₁ ρ₁) (ma : W.mem a₁ d₁) (hx : W.mem x₁ i₁) :
    FreshSection R Y₁ i₁ μ₁ a₁ x₁ := by
  obtain ⟨Q,U,n,A,B,C,_,E,_,_,_,sq,cu,mn,pg,dec,_,_,_,read⟩ :=
    sep.2 _ _ _ _ _ _ _ lawW ma
  obtain ⟨o,_,inside⟩ := lawW.1.1.1
  obtain ⟨X,rx⟩ := sep.1 x₁ ((inside _).mp hx).1
  obtain ⟨l,W',R',p,_,sp,cs,_,_,I,b',μ',p',d',ρ',_,_,_,a',_,_,_,x',eq,pg',dec',wt',mx,hx',_,_,null,_⟩ :=
    read x₁ X hx rx
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,G,P,pt,ps,law,arr,rp⟩ := pair
  have rk := pg.2.2.2.2.2
  refine ⟨l,sp.1,sp.2.1,?_,?_⟩
  · intro zero m mm outside
    exact fresh_slice_avoid R G P pt ps law arr rp sq cu sp cs eq rk mn dec dec'
      wt'.1 pg' wt'.2.1 mm outside hx hx' mx (null.mp zero)
  intro pos J block
  exact fresh_slice_hit R G P pt ps law arr rp sq cu sp cs eq rk mn dec dec'
    wt'.1 pg' wt'.2.1 block.1 block.2.1 block.2.2 hx hx' mx (mt null.mpr pos)

theorem omitted_null (pair : Sampled R i₁ X₁ Y₁)
    (hx : W.mem x₁ i₁) (om : OmittedAt R i₁ μ₁ a₁ x₁ y₁ α₁)
    (read : y₁ = W.app Y₁ α₁) (null : NullSection W i₁ μ₁ a₁ x₁) :
    ¬ W.atPair a₁ x₁ y₁ := by
  obtain ⟨l,W',R',p,j,Q,U,n,sp,cs,mj,out,rfl,sq,cu,mn,A,B,C,pg,dec,
    I,b',μ',p',d',ρ',_,_,_,a',_,_,_,x',eq,pg',dec',wt',mx,hx',zero,_⟩ := om
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,G,P,pt,ps,law,arr,rp⟩ := pair
  rw [read]
  exact fresh_slice_avoid R G P pt ps law arr rp sq cu sp cs eq pg.2.2.2.2.2 mn dec dec'
    wt'.1 pg' wt'.2.1 mj out hx hx' mx (zero.mp null)

def TraceNull (W : ZFCModel.{0}) (i μ d s : W.obj) :=
  ∀ a, W.mem a d → ∃ h, W.sub h i ∧ W.AtMost h W.omega ∧
    ∀ x, W.mem x i → ¬ W.mem x h → NullSection W i μ a x → ¬ W.atPair a x (W.app s x)

theorem seed_avoids {D' c' : W.obj} (pair : Sampled R i₁ X₁ Y₁)
    (ex : Exceptional R i₁ b₁ μ₁ p₁ d₁ ρ₁ F₁)
    (sel : Selected W i₁ (R.old k) F₁ Y₁ D' α₁ c' S₁) :
    TraceNull W i₁ μ₁ d₁ S₁ := by
  intro a ma
  obtain ⟨h,sub,sm,om⟩ := outside ex sel a ma
  exact ⟨h,sub,sm,fun x hx ne =>
    omitted_null pair hx (om _ hx ne) (sel.2.2.2.2.1 _ hx).2⟩

end
end IU11121.Spectra.FreshRows
