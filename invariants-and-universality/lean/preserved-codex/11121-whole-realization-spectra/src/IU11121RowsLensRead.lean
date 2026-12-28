import IU11121RowsLensAvoid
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


variable {x' b' c' f' g' L' U' I' X' Y' B' μ' : W.obj}
variable {c₀ f₀ b₁ c₁ f₁ g₁ r₁ : V.obj}
variable (R : RandomOver V W k) (P₀ : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V j x b c f g)
include P₀ P

def AxisStream {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (U' : W.obj) (h v : V.obj) (T' : W.obj) :=
  Recurrent W T' ∧ ∀ n, V.mem n V.omega →
    W.app T' (R.old n) = W.app U' (R.old (V.app h (V.ordered v n)))

def SamplePoint {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (U' : W.obj) (h : V.obj) (I' X' Y' : W.obj) :=
  W.mem X' I' ∧ W.mem Y' I' ∧ Interval W.toSets I' ∧
  ∃ a b c f g l M N, Data W W.omega a b c f g ∧ Ranks W a b g l ∧
    AxisStream R U' h V.empty M ∧ AxisStream R U' h V.one N ∧
    W.app l M = X' ∧ W.app l N = Y'

theorem stream_probe {T' : W.obj}
    (A : Data V V.omega y b₁ c₁ f₁ g₁) (A' : Data W W.omega x' b' c' f' g')
    (arr : ArrayBit R U') (rank : Ranks V y b₁ g₁ r₁) (unit : OpenUnit V (V.app g₁ y) i)
    (rank' : Ranks W x' b' g' L') (int' : Interval W.toSets I')
    (wide : Lens V R.bits R.space j x h q) (ax : Axis V j x y v s)
    (out : AxisStream R U' h v T') (mx : W.mem (W.app L' T') I')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map F V.omega Q) (of' : V.Onto F V.omega Q) (mn : V.mem n V.omega) (t : V.obj) :
    ∃ d, V.mem d b ∧ (∀ z, V.mem z d ↔ V.mem z x ∧ V.mem (V.app r₁ (V.app s z)) i ∧
      Probe V F n t (V.app r₁ (V.app s z))) ∧
      (ReadsEvent R j h d ↔ Probe W (R.old F) (R.old n) (R.old t) (W.app L' T')) := by
  obtain ⟨_,axis,loc⟩ := ax
  obtain ⟨u,p,narrow,comp,view⟩ := combine_views R A.alg.1 wide axis
  have bl : BlockRead R U' u T' := by
    refine ⟨out.1.1,fun m mm => ?_⟩
    rw [out.2 _ mm,comp _ mm,loc _ mm]
  obtain ⟨a,ma,ev,read⟩ := rank_probe R P₀ A narrow arr bl out.1 rank A' rank'
    unit int' mx sq mf of' mn t
  obtain ⟨d,md,pd,_⟩ := axis.law_readout P A ma
  obtain ⟨e,_,pe,_⟩ := wide.law_readout P₀ P md
  have coeff : Pre V.toSets R.space p a e := by
    intro z
    rw [pe,pd]
    exact and_congr_right fun mz => by rw [view _ mz,and_iff_right (wide.mp.2 _ mz).1]
  refine ⟨d,md,?_,?_⟩
  · intro z
    rw [pd,ev]
    exact and_congr_right fun mz => and_iff_right (axis.mp.2 _ mz).1
  rw [read_iff_filter P R P₀ md wide pe,← read_iff_filter A R P₀ ma narrow coeff,read]

theorem stream_window (arr : ArrayBit R U') (ps : PlaneSample V j x b g i B μ t D z ρ)
    (point : SamplePoint R U' h I' X' Y') (sq : ProdSet V.toSets V.omega V.omega Q)
    (book : Catalog V Q L J E I F) (mn : V.mem n V.omega)
    (test : PointTest R j x b z ρ h a r)
    (da : ∀ x y, V.atPair a x y ↔ V.mem x i ∧ V.mem y i ∧ Window V F I V.empty n x y) :
    W.mem (R.old r) R.G ↔ Window W (R.old F) (R.old I) (R.old V.empty) (R.old n) X' Y' := by
  obtain ⟨md,s,v,m,word⟩ := catalog_row book mn
  obtain ⟨_,_,_,mf,of',mF,_⟩ := book
  obtain ⟨_,_,_,e,_,_,pe,wide,_,read⟩ := test
  obtain ⟨_,_,_,_,_,_,A,rank,unit,_,_,_,_,_,_,_,_,ax,ay,lx,ly,ev⟩ := ps
  obtain ⟨mx,my,int',_,_,_,_,_,_,_,_,A',rank',outX,outY,rfl,rfl⟩ := point
  obtain ⟨a₁,m₁,d₁,r₁⟩ := stream_probe R P₀ P A A' arr rank unit rank' int' wide
    lx outX mx sq mf of' m s
  obtain ⟨a₂,m₂,d₂,r₂⟩ := stream_probe R P₀ P A A' arr rank unit rank' int' wide
    ly outY my sq mf of' m v
  have cap : Intersection V.toSets a₁ a₂ e := by
    intro o
    rw [pe,d₁,d₂]
    constructor
    · rintro ⟨mo,mem⟩
      rw [ev.2 _ mo] at mem
      have good := (da _ _).mp mem
      rw [window_iff mF word mn] at good
      exact ⟨⟨mo,good.1,good.2.2.1 rfl⟩,mo,good.2.1,good.2.2.2⟩
    rintro ⟨⟨mo,x,hx⟩,_,y,hy⟩
    rw [ev.2 _ mo]
    exact ⟨mo,(da _ _).mpr ⟨x,y,(window_iff mF word mn).mpr ⟨fun _ => hx,hy⟩⟩⟩
  rw [window_lift R mF word mn,← read,read_meet R P₀ P wide m₁ m₂ cap,r₁,r₂]
  simp only [forall_true_left]

end
end IU11121.Spectra.FreshRows
