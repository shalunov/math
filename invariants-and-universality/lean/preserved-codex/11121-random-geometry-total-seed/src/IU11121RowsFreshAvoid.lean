import IU11121RowsBanks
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


variable {x' b' c' f' g' L' U' I' X' Y' B' μ' : W.obj}
variable {c₀ f₀ b₁ c₁ f₁ g₁ r₁ : V.obj}
variable (R : RandomOver V W k) (G : Data V R.bits R.space R.events c₀ f₀ R.ν)
  (P : Data V j x b c f g)
include G P

variable {H l₀ : V.obj} {H' E' : W'.obj}
variable (pt : PairTests R U' j x b g l₀ H)
  (ps : PlaneSample V j x b g i B μ t D z ρ) (law : Law V i B μ t D ρ)
include pt ps law

variable {a₁ : W.obj} {i₂ b₂ μ₂ p₂ d₂ ρ₂ a₂ : W'.obj}
variable (arr : ArrayBit R U') (rp : RealPair R U' l₀ I' B' μ' X' Y')
  (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
  (sp : Subproduct R R' p) (codes : CodeSupport R')
  (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
  (rank : Ranked W C₁) (hn : V.mem n V.omega)
  (dec : Decodes W I' A₁ B₁ C₁ (R.old n) a₁)
  (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
  (law' : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
  (pg : Program W' i₂ (R'.old Q) (R'.old U) A₂ B₂ C₂)
  (ma : W'.mem a₂ d₂)
include arr rp sq cube sp codes eq rank hn dec dec' law' pg ma

variable (hm : V.mem m k) (outside : ¬ V.mem m l)
include hm outside

theorem fresh_plane_avoid (null : W'.app ρ₂ a₂ = W'.empty) :
    ¬ W.atPair a₁ (W.app X' (R.old m)) (W.app Y' (R.old m)) := by
  obtain ⟨L,E,C,I,F,book⟩ := catalog sq
  obtain ⟨A,mA,da,cost⟩ := plane_price R' law law' sq book
  have pr := law'.2.2.1
  obtain ⟨h,meas,val⟩ := same_map pr.1
  obtain ⟨T,sub,bank⟩ := coded_bank R' sq cube book hn dec' law' pg ma pr meas ma null V.empty
  obtain ⟨w,mw,miss⟩ := avoid_windows R G P pt ps law arr rp sq book sp codes sub hm outside mA da (by
    intro a u d fin cup cov hit
    obtain ⟨e,me,no,inside⟩ := bank_price R' pr meas bank a
    apply no
    apply cost u d fin cup e me _ _ ((lift_mem R' _ _).mpr hit)
    intro j mj x y mx my win
    have mem := (prod_mem law'.2.1.1).mpr ⟨mx,my⟩
    exact inside j _ x y (fin.1 _ mj) (cov _ mj) mem (val _ mem) win)
  obtain ⟨mx,my⟩ := pair_members rp hm
  obtain ⟨r,mr,no,rd⟩ := bank_read sp codes sq cube book eq rank hn dec dec' law'.2.1.1
    meas bank mw mx my (fun ne => (ne rfl).elim) miss
  rw [val _ mr] at rd
  exact mt rd.mp no

theorem fresh_slice_avoid (hx : W.mem x₁ I') (hx' : W'.mem x₂ i₂) (mx : Matches R R' Q x₁ x₂)
    (null : NullSection W' i₂ μ₂ a₂ x₂) :
    ¬ W.atPair a₁ x₁ (W.app Y' (R.old m)) := by
  obtain ⟨L,E,C,I,F,book⟩ := catalog sq
  obtain ⟨A,mA,da,cost⟩ := slice_price R' law law' sq book
  have pr := law'.1.2.1
  obtain ⟨h,meas,val⟩ := slice_map pr.1 law'.2.1 hx'
  obtain ⟨v,mv,sec⟩ := sections pr.1 law'.2.1 ma
  obtain ⟨u,hu,zero⟩ := null
  obtain rfl := section_eq hu (sec _ hx')
  obtain ⟨T,sub,bank⟩ := coded_bank R' sq cube book hn dec' law' pg ma pr meas
    (mv.2 _ hx').1 zero V.one
  have one (Z : ZFCModel.{0}) {l : V.obj} (S : RandomOver V Z l) :
      S.old V.one ≠ Z.empty := by
    rw [← lift_empty S]
    exact fun e => Forcing.one_ne V.laws (S.inj _ _ e)
  obtain ⟨w,mw,miss⟩ := avoid_windows R G P pt ps law arr rp sq book sp codes sub hm outside mA da (by
    intro a s d fin cup cov hit
    obtain ⟨e,me,no,inside⟩ := bank_price R' pr meas bank a
    apply no
    apply cost s d fin cup e me _ _ ((lift_mem R' _ _).mpr hit)
    intro j mj y my win
    exact inside j y x₂ y (fin.1 _ mj) (cov _ mj) my (val _ my)
      (window_ignore (one W' R') win _))
  obtain ⟨_,my⟩ := pair_members rp hm
  obtain ⟨r,mr,no,rd⟩ := bank_read sp codes sq cube book eq rank hn dec dec' law'.2.1.1
    meas bank mw hx my (by
      intro _ z x y mz e
      rw [val _ mz] at e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := W') e
      exact mx) (fun j mj hit win => miss j mj hit (window_ignore (one W R) win _))
  rw [val _ mr] at rd
  exact fun hit => no ((hu _).mpr ⟨mr,rd.mp hit⟩)

end
end IU11121.Spectra.FreshRows
