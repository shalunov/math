import IU11121RowsSchedule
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


variable {i₁ a₁ : W.obj} {i₂ b₂ μ₂ p₂ d₂ ρ₂ a₂ r₂ s₂ c₂ h₂ S₂ ν₂ : W'.obj}
theorem coded_bank (R' : RandomOver V W' l)
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (book : Catalog V Q L J D f F)
    (hn : V.mem n V.omega)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (law : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
    (pg : Program W' i₂ (R'.old Q) (R'.old U) A₂ B₂ C₂) (ma : W'.mem a₂ d₂)
    (pr : Probability W'.toSets S₂ c₂ ν₂)
    (meas : Meas W'.toSets S₂ c₂ p₂ d₂ h₂)
    (ms : W'.mem s₂ c₂) (zero : W'.app ν₂ s₂ = W'.empty) (u : V.obj) :
    ∃ T, W'.sub T (R'.old Q) ∧ Bank W' S₂ c₂ ν₂ h₂ s₂ p₂
      (R'.old f) A₂ B₂ C₂ (R'.old F) (R'.old u) T := by
  have sq' := lift_set_product R' sq
  have cu := lift_set_product R' cube
  have mf := book.2.2.2.1
  have map := (lift_map R' mf).1
  have ont := onto_lift R' mf book.2.2.2.2.1
  rw [lift_omega] at sq' cu map
  obtain ⟨r,ev,_⟩ := evaluation law sq' pg ((old_nat R' _).mpr hn) ma dec'
  exact build_bank pr meas sq' cu map ont ev pg ms zero _ _

theorem bank_price (R' : RandomOver V W' l) {T : W'.obj}
    (pr : Probability W'.toSets S₂ c₂ ν₂) (meas : Meas W'.toSets S₂ c₂ p₂ d₂ h₂)
    (bank : Bank W' S₂ c₂ ν₂ h₂ s₂ p₂ (R'.old f) A₂ B₂ C₂ (R'.old F) (R'.old u) T)
    (a : N V) :
    ∃ e, W'.mem e c₂ ∧ ¬ W'.mem (R'.old (frac 1 (a+1+1))) (W'.app ν₂ e) ∧
      ∀ j z x y, V.mem j V.omega → W'.mem (R'.old (V.ordered a.val j)) T →
        W'.mem z S₂ → W'.app h₂ z = W'.ordered x y →
        Window W' (R'.old F) (R'.old f) (R'.old u) (R'.old j) x y → W'.mem z e := by
  obtain ⟨G,H,_,_,⟨_,e,t,me,te,no,out⟩,ex,row⟩ := bank _ ((old_nat R' _).mpr a.num)
  obtain ⟨_,mv⟩ := pr.2.1
  refine ⟨e,me,?_,?_⟩
  · have one : R'.old V.one = W'.one := by unfold Sets.one;rw [lift_succ,lift_empty]
    change ¬ W'.mem (R'.old (V.ordered V.one (a+1+1).val)) (W'.app ν₂ e)
    rw [map_at mv te,next_val,next_val,lift_ordered,one,lift_succ,lift_succ]
    exact no
  intro j z x y mj hit mz eq w
  rw [lift_ordered] at hit
  have m := (row _ ((old_nat R' _).mpr mj)).mp hit
  by_contra ne
  exact ((ex _).mp m).2 x y (out z _ mz ne (eq ▸ (meas.1.2 _ mz).2)) w

theorem bank_read {T : W'.obj}
    (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (book : Catalog V Q L J D f F)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (rank : Ranked W C₁) (hn : V.mem n V.omega)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (pr : ProdSet W'.toSets i₂ i₂ p₂) (meas : Meas W'.toSets S₂ c₂ p₂ d₂ h₂)
    (bank : Bank W' S₂ c₂ ν₂ h₂ s₂ p₂ (R'.old f) A₂ B₂ C₂ (R'.old F) (R'.old u) T)
    (mw : V.mem w V.omega) (hx : W.mem x₁ i₁) (hy : W.mem y₁ i₁)
    (fixed : u ≠ V.empty → ∀ z x y, W'.mem z S₂ → W'.app h₂ z = W'.ordered x y → Matches R R' Q x₁ x)
    (miss : ∀ j, V.mem j V.omega → W'.mem (R'.old (V.ordered w j)) T →
       ¬ Window W (R.old F) (R.old f) (R.old u) (R.old j) x₁ y₁) :
    ∃ z, W'.mem z S₂ ∧ ¬ W'.mem z s₂ ∧ (W.atPair a₁ x₁ y₁ ↔ W'.mem (W'.app h₂ z) a₂) := by
  obtain ⟨G,H,bd,sub,img,ex,row⟩ := bank _ ((old_nat R' _).mpr mw)
  obtain ⟨x,y,m,read⟩ := closure_read sp cs sq cube book eq rank hn dec dec' bd
    (fun _ _ h => (prod_mem pr).mp (sub _ h)) ex hx hy (by
      intro ne x y m
      obtain ⟨z,mz,_,e⟩ := img.1 _ m
      exact fixed ne z x y mz (map_at meas.1 e)) (by
      intro j mj hit
      exact miss _ mj (by rw [lift_ordered];exact (row _ ((old_nat R' _).mpr mj)).mpr hit))
  obtain ⟨z,mz,no,e⟩ := img.1 _ m
  exact ⟨z,mz,no,by rw [map_at meas.1 e];exact read⟩

end
end IU11121.Spectra.FreshRows
