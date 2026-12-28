import IU11121RowsLensRead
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

variable {a₁ i₁ b₁' μ₁ p₁ d₁ ρ₁ : W.obj} {i₂ b₂ μ₂ p₂ d₂ ρ₂ a₂ : W'.obj}

theorem coded_avoidance (ps : PlaneSample V j x b g i B μ t D z ρ) (law : Law V i B μ t D ρ)
    (arr : ArrayBit R U') (sq : ProdSet V.toSets V.omega V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U)
    (sp : Subproduct R R' p) (codes : CodeSupport R')
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (rank : Ranked W C₁) (hn : V.mem n V.omega)
    (dec : Decodes W I' A₁ B₁ C₁ (R.old n) a₁)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (law' : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
    (pg : Program W' i₂ (R'.old Q) (R'.old U) A₂ B₂ C₂)
    (ma : W'.mem a₂ d₂) (zero : W'.app ρ₂ a₂ = W'.empty)
    (mh : V.Map h j R.bits) (inj : V.InjOn h j)
    (outside : ∀ n, V.mem n j → ¬ V.mem (V.app h n) R'.bits)
    (pt : SamplePoint R U' h I' X' Y') : ¬ W.atPair a₁ X' Y' := by
  obtain ⟨L,E,C,I,F,book⟩ := catalog sq
  obtain ⟨A,mA,da,cost⟩ := plane_price R' law law' sq book
  have pr := law'.2.2.1
  obtain ⟨w,meas,val⟩ := same_map pr.1
  obtain ⟨T,sub,bank⟩ := coded_bank R' sq cube book hn dec' law' pg ma pr meas ma zero V.empty
  obtain ⟨q,mq,view⟩ := project_map P₀.alg.1 P.alg.1 mh
  have ls : Lens V R.bits R.space j x h q := ⟨mh,inj,mq,view⟩
  have sb : V.sub (omitE V R.bits R'.bits) R.bits := fun _ m => ((onO _ _ _ _).mp m).1
  have dis : Disjoint V.toSets R'.bits (omitE V R.bits R'.bits) :=
    fun _ a b => ((onO _ _ _ _).mp b).2 a
  obtain ⟨k,mk,out⟩ := view_avoids R P₀ P ps law sp codes sq sub ls sb dis
    (fun j m => (onO _ _ _ _).mpr ⟨(mh.2 _ m).1,outside j m⟩) mA (by
      intro a u d fin cup cov hit
      obtain ⟨e,me,no,inside⟩ := bank_price R' pr meas bank a
      apply no
      apply cost u d fin cup e me _ _ ((lift_mem R' _ _).mpr hit)
      intro j mj x y mx my win
      have mem := (prod_mem law'.2.1.1).mpr ⟨mx,my⟩
      exact inside j _ x y (fin.1 _ mj) (cov _ mj) mem (val _ mem) win)
  obtain ⟨r,mr,no,rd⟩ := bank_read sp codes sq cube book eq rank hn dec dec' law'.2.1.1
    meas bank mk pt.1 pt.2.1 (fun ne => (ne rfl).elim) (by
      intro j mj hit win
      obtain ⟨_,test,miss⟩ := out _ mj hit
      exact miss ((stream_window R P₀ P arr ps pt sq book mj test (da j mj)).mpr win))
  rw [val _ mr] at rd
  exact mt rd.mp no

def OffRows (V : ZFCModel.{0}) (j h l : V.obj) :=
  ∀ n, V.mem n j → ∀ m v, V.mem m l → V.app h n ≠ V.ordered m v

theorem free_pair_avoidance (ps : PlaneSample V j x b g i B μ t D z ρ)
    (law : Law V i B μ t D ρ) (arr : ArrayBit R U') (refl : Reflections R)
    (lawW : Law W i₁ b₁' μ₁ p₁ d₁ ρ₁) (ma : W.mem a₁ d₁) (zero : W.app ρ₁ a₁ = W.empty) :
    ∃ l, V.sub l k ∧ V.AtMost l V.omega ∧ ∀ h, V.Map h j R.bits → V.InjOn h j →
      OffRows V j h l → ∀ X' Y', SamplePoint R U' h i₁ X' Y' → ¬ W.atPair a₁ X' Y' := by
  obtain ⟨Q,U,n,A,B,C,_,sq,cu,mn,pg,dec,_,_,_,w,wt,restrict,_⟩ :=
    refl _ _ _ _ _ _ _ lawW ma
  obtain ⟨l,W',R',p,_,sp,cs,_,_,I,b',μ',p',d',ρ',_,_,_,a',_,_,w',eq,pg',dec',wt',_,nil,_⟩ := restrict
  rw [wt.2.2.2.2.2.1,wt'.2.2.2.2.2.1] at nil
  refine ⟨_,sp.1,sp.2.1,fun h mh inj off X Y pt =>
    coded_avoidance R P₀ P ps law arr sq cu sp cs eq pg.2.2.2.2.2 mn dec dec'
      wt'.1 pg' wt'.2.1 (nil.mp zero) mh inj ?_ pt⟩
  intro j mj m
  obtain ⟨u,v,mu,_,e⟩ := (R'.product.1 _).mp m
  exact off _ mj u v mu e

end
end IU11121.Spectra.FreshRows
