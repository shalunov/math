import IU11121RowsGap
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


variable {i₁ a₁ : W.obj} {i₂ b₂ μ₂ p₂ d₂ ρ₂ a₂ r₂ s₂ : W'.obj}


theorem positive_slice_cover (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (book : Catalog V Q L J D f F)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (rank : Ranked W C₁) (hn : V.mem n V.omega)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (law : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
    (pg : Program W' i₂ (R'.old Q) (R'.old U) A₂ B₂ C₂)
    (ma : W'.mem a₂ d₂)
    (hx : W.mem x₁ i₁) (hx' : W'.mem x₂ i₂) (mx : Matches R R' Q x₁ x₂)
    (pos : ¬ NullSection W' i₂ μ₂ a₂ x₂) :
    ∃ H t, W'.sub H W'.omega ∧ W'.mem t b₂ ∧
      (∃ α β : N V, 0 < α ∧ α < β ∧ ¬ W'.mem (R'.old (frac α β)) (W'.app μ₂ t)) ∧
      (∀ j y, W'.mem j H → W'.mem y i₂ →
        Window W' (R'.old F) (R'.old f) (R'.old V.one) j y y → W'.mem y t) ∧
      ∀ y, W.mem y i₁ → ¬ W.atPair a₁ x₁ y →
        ∃ j, V.mem j V.omega ∧ W'.mem (R'.old j) H ∧
          Window W (R.old F) (R.old f) (R.old V.one) (R.old j) y y := by
  have sq' := lift_set_product R' sq
  have cu := lift_set_product R' cube
  have mf := book.2.2.2.1
  have map := (lift_map R' mf).1
  have ont := onto_lift R' mf book.2.2.2.2.1
  rw [lift_omega] at sq' cu map
  obtain ⟨r,ev,_⟩ := evaluation law sq' pg ((old_nat R' _).mpr hn) ma dec'
  obtain ⟨h,meas,val⟩ := slice_map law.1.2.1.1 law.2.1 hx'
  obtain ⟨a,mA,sec⟩ := sections law.1.2.1.1 law.2.1 ma
  have mh := (mA.2 _ hx').1
  have nz : W'.app μ₂ (W'.app a x₂) ≠ W'.empty := fun h => pos ⟨_,sec _ hx',h⟩
  obtain ⟨M,hm,use⟩ := gap_outside law.1.2.1 mh nz
  obtain ⟨e,G,me,sm,sub,bd,read⟩ :=
    bounded_image law.1.2.1 meas sq' cu map ont ev pg hm (W'.app a x₂)
  obtain ⟨t,mt,dt,α,β,pa,lt,no⟩ := use e me sm
  obtain ⟨a₀,rfl⟩ := num_onto R' α
  obtain ⟨b₀,rfl⟩ := num_onto R' β
  obtain ⟨H,ex⟩ := mark W' (R'.old F) (R'.old f) (R'.old V.one) G
  have pair (x y) (xy : W'.atPair G x y) :
      x₂ = x ∧ W'.atPair a₂ x₂ y := by
    obtain ⟨z,mz,_,zt,edge⟩ := (read _).mp xy
    rw [val _ mz] at edge
    obtain ⟨eqx,rfl⟩ := ordered_inj (M := W') edge
    exact ⟨eqx,((sec _ hx' _).mp zt).2⟩
  have one (Z : ZFCModel.{0}) {l : V.obj} (S : RandomOver V Z l) :
      S.old V.one ≠ Z.empty := by
    rw [← lift_empty S]
    exact fun e => Forcing.one_ne V.laws (S.inj _ _ e)
  refine ⟨H,t,fun _ m => ((ex _).mp m).1,mt,⟨a₀,b₀,(num_pos R').mp pa,
    (num_lt R').mp lt,by rw [num_frac];exact no⟩,?_,?_⟩
  · intro j y mj my hit
    apply (dt _ my).mpr
    by_cases m : W'.mem y (W'.app a x₂)
    · right
      by_contra ne
      exact ((ex _).mp mj).2 x₂ y ((read _).mpr
        ⟨y,my,ne,m,val _ my⟩) (window_ignore (one W' R') hit _)
    exact .inl m
  intro y my miss
  by_contra avoid
  obtain ⟨a,b,hg,rd⟩ := closure_read sp cs sq cube book eq rank hn dec dec' bd
    (fun _ _ h => (prod_mem law.2.1.1).mp (sub _ h)) ex hx my
    (fun _ _ _ h => (pair _ _ h).1 ▸ mx)
    (fun j mj hj w => avoid ⟨_,mj,hj,window_ignore (one W R) w _⟩)
  obtain ⟨rfl,pairhit⟩ := pair _ _ hg
  exact miss (rd.mpr pairhit)

theorem positive_plane_cover (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (book : Catalog V Q L J D f F)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (rank : Ranked W C₁) (hn : V.mem n V.omega)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (law : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
    (pg : Program W' i₂ (R'.old Q) (R'.old U) A₂ B₂ C₂)
    (ma : W'.mem a₂ d₂)
    (pos : W'.app ρ₂ a₂ ≠ W'.empty) :
    ∃ H t, W'.sub H W'.omega ∧ W'.mem t d₂ ∧
      (∃ α β : N V, 0 < α ∧ α < β ∧ ¬ W'.mem (R'.old (frac α β)) (W'.app ρ₂ t)) ∧
      (∀ j x y, W'.mem j H → W'.mem x i₂ → W'.mem y i₂ →
        Window W' (R'.old F) (R'.old f) (R'.old V.empty) j x y → W'.atPair t x y) ∧
      ∀ x y, W.mem x i₁ → W.mem y i₁ → ¬ W.atPair a₁ x y →
        ∃ j, V.mem j V.omega ∧ W'.mem (R'.old j) H ∧
          Window W (R.old F) (R.old f) (R.old V.empty) (R.old j) x y := by
  obtain ⟨M,hm,use⟩ := gap_outside law.2.2.1 ma pos
  obtain ⟨H,e,sub,me,small,inside,cover⟩ := plane_cover sp cs sq cube book eq rank hn
    dec dec' law pg ma hm False
  obtain ⟨t,mt,dt,α,β,pa,lt,no⟩ := use e me small
  obtain ⟨a₀,rfl⟩ := num_onto R' α
  obtain ⟨b₀,rfl⟩ := num_onto R' β
  refine ⟨H,t,sub,mt,⟨a₀,b₀,(num_pos R').mp pa,(num_lt R').mp lt,
    by rw [num_frac];exact no⟩,?_,fun x y mx my miss =>
      cover x y mx my (iff_false_intro miss)⟩
  exact fun j x y mj mx my w => (dt _ ((prod_mem law.2.1.1).mpr ⟨mx,my⟩)).mpr
    ((inside j x y mj mx my w).imp_left (fun h => h.mp))

end
end IU11121.Spectra.FreshRows
