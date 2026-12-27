import IU11121RowsFreshAvoid
import IU11121RecursiveSchedule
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

def Block (V : ZFCModel.{0}) (k l J : V.obj) :=
  ¬ FiniteSet V J ∧ V.sub J k ∧ ∀ m, V.mem m J → ¬ V.mem m l

def FreshPlane {V W : ZFCModel.{0}} {k : V.obj}
    (R : RandomOver V W k) (X Y a ρ : W.obj) :=
  ∃ l, V.sub l k ∧ V.AtMost l V.omega ∧
    (W.app ρ a = W.empty → ∀ m, V.mem m k → ¬ V.mem m l →
      ¬ W.atPair a (W.app X (R.old m)) (W.app Y (R.old m))) ∧
    (W.app ρ a ≠ W.empty → ∀ J, Block V k l J →
       ∃ m, V.mem m J ∧ W.atPair a (W.app X (R.old m)) (W.app Y (R.old m)))

def FreshSection {V W : ZFCModel.{0}} {k : V.obj}
    (R : RandomOver V W k) (Y i μ a x : W.obj) :=
  ∃ l, V.sub l k ∧ V.AtMost l V.omega ∧
    (NullSection W i μ a x → ∀ m, V.mem m k → ¬ V.mem m l →
      ¬ W.atPair a x (W.app Y (R.old m))) ∧
    (¬ NullSection W i μ a x → ∀ J, Block V k l J →
       ∃ m, V.mem m J ∧ W.atPair a x (W.app Y (R.old m)))

def Sampled {V W : ZFCModel.{0}} {k : V.obj}
    (R : RandomOver V W k) (I X Y : W.obj) :=
  ∃ c₀ f₀ j x b c f g H l₀ i B μ t D z ρ U' B' μ',
    Data V R.bits R.space R.events c₀ f₀ R.ν ∧ Data V j x b c f g ∧
    PairTests R U' j x b g l₀ H ∧ PlaneSample V j x b g i B μ t D z ρ ∧
    Law V i B μ t D ρ ∧ ArrayBit R U' ∧ RealPair R U' l₀ I B' μ' X Y

theorem sampled (prep : Prepared R) (int : Interval W.toSets i₁) :
    ∃ X Y S T, Sampled R i₁ X Y ∧ PartialGraph W (R.old k) i₁ X Y S T := by
  obtain ⟨arr,c₀,f₀,old,ar,j,x,b,c,f,g,l₀,H,i,B,μ,t,D,z,ρ,P,_,_,pt,ps,rect,_,_,
    I,B',μ',X,Y,S,T,rp,gr,_⟩ := prep.1.1
  obtain rfl := same_interval int rp.1.1.1
  have law : Law V i B μ t D ρ := by
    have cp := ps
    obtain ⟨_,_,_,_,_,_,_,_,_,lb,_,_,_,pr,ds,_⟩ := cp
    exact ⟨lb,pr,ds.1,rect,j,x,b,g,z,ps⟩
  exact ⟨X,Y,S,T,⟨c₀,f₀,j,x,b,c,f,g,H,l₀,i,B,μ,t,D,z,ρ,arr,B',μ',
    old.asData,P.asData,pt,ps,law,ar,rp⟩,gr⟩

theorem outer_plane (refl : Reflections R) (pair : Sampled R i₁ X₁ Y₁)
    (lawW : Law W i₁ b₁ μ₁ p₁ d₁ ρ₁) (ma : W.mem a₁ d₁) :
    FreshPlane R X₁ Y₁ a₁ ρ₁ := by
  obtain ⟨Q,U,n,A,B,C,_,sq,cu,mn,pg,dec,_,_,_,w,wt,restrict,_⟩ :=
    refl _ _ _ _ _ _ _ lawW ma
  obtain ⟨l,W',R',p,_,sp,cs,_,_,I,b',μ',p',d',ρ',_,_,_,a',_,_,w',eq,pg',dec',wt',_,zero,_⟩ := restrict
  rw [wt.2.2.2.2.2.1,wt'.2.2.2.2.2.1] at zero
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,G,P,pt,ps,law,arr,rp⟩ := pair
  have rk := pg.2.2.2.2.2
  refine ⟨l,sp.1,sp.2.1,?_,?_⟩
  · intro null m mm outside
    exact fresh_plane_avoid R G P pt ps law arr rp sq cu sp cs eq rk mn dec dec'
      wt'.1 pg' wt'.2.1 mm outside (zero.mp null)
  intro pos J block
  exact fresh_plane_hit R G P pt ps law arr rp sq cu sp cs eq rk mn dec dec'
    wt'.1 pg' wt'.2.1 block.1 block.2.1 block.2.2 (mt zero.mpr pos)

end
end IU11121.Spectra.FreshRows
