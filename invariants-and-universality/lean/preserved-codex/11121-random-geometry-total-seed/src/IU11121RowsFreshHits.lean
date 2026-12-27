import IU11121RowsWindowCost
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


theorem pair_members {U' I' B' μ' X' Y' : W.obj}
    (pair : RealPair R U' l I' B' μ' X' Y') (mm : V.mem m k) :
    W.mem (W.app X' (R.old m)) I' ∧ W.mem (W.app Y' (R.old m)) I' := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,b⟩ := pair
  have old := (lift_mem R _ _).mpr mm
  exact ⟨(a.1.2 _ old).1,(b.1.2 _ old).1⟩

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

variable (big : ¬ FiniteSet V J) (inside : V.sub J k)
  (outside : ∀ m, V.mem m J → ¬ V.mem m l)
include big inside outside

theorem fresh_plane_hit (pos : W'.app ρ₂ a₂ ≠ W'.empty) :
    ∃ m, V.mem m J ∧ W.atPair a₁ (W.app X' (R.old m)) (W.app Y' (R.old m)) := by
  obtain ⟨L,E,C,I,F,book⟩ := catalog sq
  obtain ⟨A,mA,da,cost⟩ := plane_price R' law law' sq book
  obtain ⟨h,e,sh,me,⟨α,β,ha,gap,no⟩,inside',cover⟩ :=
    positive_plane_cover sp codes sq cube book eq rank hn dec dec' law' pg ma pos
  obtain ⟨m,mm,avoid⟩ := escape_windows R G P pt ps law arr rp sq book sp codes sh
    big inside outside mA da ha gap (by
      intro u a fin cup cov h
      exact no (cost _ _ fin cup _ me (fun j mj x y => inside' _ x y (cov _ mj)) _
        ((lift_mem R' _ _).mpr h)))
  obtain ⟨mx,my⟩ := pair_members rp (inside _ mm)
  refine ⟨m,mm,?_⟩
  by_contra miss
  obtain ⟨j,mj,hj,w⟩ := cover _ _ mx my miss
  exact avoid j mj hj w

theorem fresh_slice_hit (hx : W.mem x₁ I') (hx' : W'.mem x₂ i₂) (mx : Matches R R' Q x₁ x₂)
    (pos : ¬ NullSection W' i₂ μ₂ a₂ x₂) :
    ∃ m, V.mem m J ∧ W.atPair a₁ x₁ (W.app Y' (R.old m)) := by
  obtain ⟨L,E,C,I,F,book⟩ := catalog sq
  obtain ⟨A,mA,da,cost⟩ := slice_price R' law law' sq book
  obtain ⟨h,e,sh,me,⟨α,β,ha,gap,no⟩,inside',cover⟩ :=
    positive_slice_cover sp codes sq cube book eq rank hn dec dec' law' pg ma hx hx' mx pos
  obtain ⟨m,mm,avoid⟩ := escape_windows R G P pt ps law arr rp sq book sp codes sh
    big inside outside mA da ha gap (by
      intro u a fin cup cov h
      exact no (cost _ _ fin cup _ me (fun j mj y => inside' _ y (cov _ mj)) _
        ((lift_mem R' _ _).mpr h)))
  obtain ⟨_,my⟩ := pair_members rp (inside _ mm)
  refine ⟨m,mm,?_⟩
  by_contra miss
  obtain ⟨j,mj,hj,w⟩ := cover _ my miss
  apply avoid j mj hj
  obtain ⟨d,s,t,_,row⟩ := catalog_row book mj
  obtain ⟨_,_,_,_,_,mF,_⟩ := book
  exact (window_lift R mF row mj).mpr ⟨fun e => (Forcing.one_ne V.laws e).elim,
    ((window_lift R mF row mj).mp w).2⟩

end
end IU11121.Spectra.FreshRows
