import IU11121RowsSlice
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


theorem plane_cover (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (book : Catalog V Q L J D f F)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (rank : Ranked W C₁) (hn : V.mem n V.omega)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (law : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
    (pg : Program W' i₂ (R'.old Q) (R'.old U) A₂ B₂ C₂)
    (ma : W'.mem a₂ d₂)
    {M : N W'} (hm : 0 < M) (target : Prop) :
    ∃ H e, W'.sub H W'.omega ∧ W'.mem e d₂ ∧ IU11122.Small W' ρ₂ e M.val ∧
      (∀ j x y, W'.mem j H → W'.mem x i₂ → W'.mem y i₂ →
        Window W' (R'.old F) (R'.old f) (R'.old V.empty) j x y →
        (W'.atPair a₂ x y ↔ target) ∨ W'.atPair e x y) ∧
      ∀ x y, W.mem x i₁ → W.mem y i₁ → (W.atPair a₁ x y ↔ target) →
        ∃ j, V.mem j V.omega ∧ W'.mem (R'.old j) H ∧
          Window W (R.old F) (R.old f) (R.old V.empty) (R.old j) x y := by
  have sq' := lift_set_product R' sq
  have cu := lift_set_product R' cube
  have mf := book.2.2.2.1
  have map := (lift_map R' mf).1
  have ont := onto_lift R' mf book.2.2.2.2.1
  rw [lift_omega] at sq' cu map
  obtain ⟨r,ev,_⟩ := evaluation law sq' pg ((old_nat R' _).mpr hn) ma dec'
  obtain ⟨h,meas,val⟩ := same_map law.2.2.1.1
  obtain ⟨t,ht⟩ : ∃ t, ∀ z, W'.mem z t ↔ W'.mem z p₂ ∧ ¬ (W'.mem z a₂ ↔ target) := by
    by_cases yes : target
    · obtain ⟨t,diff⟩ := difference W'.laws p₂ a₂
      exact ⟨t,fun z => by rw [diff,iff_true_intro yes];simp⟩
    refine ⟨a₂,fun z => ?_⟩
    have sub := (W'.laws.power_spec _ _).mp (law.2.2.1.1.1 _ ma)
    rw [iff_false_intro yes]; simp only [iff_false,not_not]
    exact (and_iff_right_of_imp (sub z)).symm
  obtain ⟨e,G,me,sm,sub,bd,read⟩ :=
    bounded_image law.2.2.1 meas sq' cu map ont ev pg hm t
  obtain ⟨H,ex⟩ := mark W' (R'.old F) (R'.old f) (R'.old V.empty) G
  refine ⟨H,e,fun _ m => ((ex _).mp m).1,me,sm,?_,?_⟩
  · intro j x y mj mx my hit
    have mp := (prod_mem law.2.1.1).mpr ⟨mx,my⟩
    by_cases m : W'.atPair a₂ x y ↔ target
    · exact .inl m
    right
    by_contra ne
    exact ((ex _).mp mj).2 x y ((read _).mpr
      ⟨_,mp,ne,(ht _).mpr ⟨mp,m⟩,val _ mp⟩) hit
  intro x y mx my hit
  by_contra avoid
  obtain ⟨a,b,hg,rd⟩ := closure_read sp cs sq cube book eq rank hn dec dec' bd
    (fun _ _ h => (prod_mem law.2.1.1).mp (sub _ h)) ex mx my
    (fun ne => (ne rfl).elim) (fun j mj hj w => avoid ⟨j,mj,hj,w⟩)
  obtain ⟨z,mz,_,zt,eqz⟩ := (read _).mp hg
  rw [val _ mz] at eqz
  subst z
  exact ((ht _).mp zt).2 (rd.symm.trans hit)

theorem null_plane_cover (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (book : Catalog V Q L J D f F)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (rank : Ranked W C₁) (hn : V.mem n V.omega)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (law : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
    (pg : Program W' i₂ (R'.old Q) (R'.old U) A₂ B₂ C₂)
    (ma : W'.mem a₂ d₂)
    (null : W'.app ρ₂ a₂ = W'.empty) {M : N W'} (hm : 0 < M) :
    ∃ H e, W'.sub H W'.omega ∧ W'.mem e d₂ ∧ IU11122.Small W' ρ₂ e M.val ∧
      (∀ j x y, W'.mem j H → W'.mem x i₂ → W'.mem y i₂ →
        Window W' (R'.old F) (R'.old f) (R'.old V.empty) j x y → W'.atPair e x y) ∧
      ∀ x y, W.mem x i₁ → W.mem y i₁ → W.atPair a₁ x y →
        ∃ j, V.mem j V.omega ∧ W'.mem (R'.old j) H ∧
          Window W (R.old F) (R.old f) (R.old V.empty) (R.old j) x y := by
  obtain ⟨H,e,sub,me,small,inside,cover⟩ := plane_cover sp cs sq cube book eq rank hn
    dec dec' law pg ma (IU11122.double_pos hm) True
  have su : IU11122.Small W' ρ₂ a₂ (M+M).val := by
    unfold IU11122.Small
    rw [null]
    exact W'.laws.empty_spec _
  obtain ⟨a,m,un⟩ := IU11122.prefix_event_pair law.2.2.1.1 ma me
  exact ⟨H,a,sub,m,IU11122.small_cup law.2.2.1 ma me un hm su small,
    fun j x y mj mx my h => (un _).mpr ((inside j x y mj mx my h).imp_left
      (fun hit => hit.mpr trivial)),fun x y mx my hit => cover x y mx my (iff_true_intro hit)⟩

end
end IU11121.Spectra.FreshRows
