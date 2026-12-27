import IU11121RowsContact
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


theorem window_ignore (hu : u ≠ V.empty)
    (w : Window V F f u j x y) (z : V.obj) : Window V F f u j z y := by
  obtain ⟨d,s,t,e,_,py⟩ := w
  exact ⟨d,s,t,e,fun h => (hu h).elim,py⟩

theorem slice_cover (sp : Subproduct R R' p) (cs : CodeSupport R')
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
    {M : N W'} (hm : 0 < M) :
    ∃ H e, W'.sub H W'.omega ∧ W'.mem e b₂ ∧ IU11122.Small W' μ₂ e M.val ∧
      (∀ j y, W'.mem j H → W'.mem y i₂ →
        Window W' (R'.old F) (R'.old f) (R'.old V.one) j y y →
        W'.atPair a₂ x₂ y ∨ W'.mem y e) ∧
      ∀ y, W.mem y i₁ → W.atPair a₁ x₁ y →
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
  obtain ⟨t,ht⟩ := W'.cut i₂ (push x₂ (W'.env a₂))
    (fun z => ¬ W'.atPair (z 2) (z 1) (z 0)) (by sets16410)
  obtain ⟨e,G,me,sm,sub,bd,read⟩ :=
    bounded_image law.1.2.1 meas sq' cu map ont ev pg hm t
  obtain ⟨H,ex⟩ := mark W' (R'.old F) (R'.old f) (R'.old V.one) G
  have pair (x y) (xy : W'.atPair G x y) :
      x₂ = x ∧ W'.mem y i₂ ∧ ¬ W'.atPair a₂ x₂ y := by
    obtain ⟨z,mz,_,zt,edge⟩ := (read _).mp xy
    rw [val _ mz] at edge
    obtain ⟨eqx,rfl⟩ := ordered_inj (M := W') edge
    exact ⟨eqx,(ht _).mp zt⟩
  have one (Z : ZFCModel.{0}) {l : V.obj} (S : RandomOver V Z l) :
      S.old V.one ≠ Z.empty := by
    rw [← lift_empty S]
    exact fun e => Forcing.one_ne V.laws (S.inj _ _ e)
  refine ⟨H,e,fun _ m => ((ex _).mp m).1,me,sm,?_,?_⟩
  · intro j y mj my hit
    by_cases m : W'.atPair a₂ x₂ y
    · exact .inl m
    right
    by_contra ne
    exact ((ex _).mp mj).2 x₂ y ((read _).mpr
      ⟨y,my,ne,(ht _).mpr ⟨my,m⟩,val _ my⟩) (window_ignore (one W' R') hit _)
  intro y my hit
  by_contra avoid
  have miss (j) (mj : V.mem j V.omega) (hj : W'.mem (R'.old j) H)
      (h : Window W (R.old F) (R.old f) (R.old V.one) (R.old j) x₁ y) : False :=
    avoid ⟨_,mj,hj,window_ignore (one W R) h _⟩
  obtain ⟨a,b,hg,rd⟩ := closure_read sp cs sq cube book eq rank hn dec dec' bd
    (fun _ _ h => (prod_mem law.2.1.1).mp (sub _ h)) ex hx my
    (fun _ _ _ h => (pair _ _ h).1 ▸ mx) miss
  obtain ⟨rfl,_,bad⟩ := pair _ _ hg
  exact bad (rd.mp hit)

theorem null_slice_cover (sp : Subproduct R R' p) (cs : CodeSupport R')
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
    (null : NullSection W' i₂ μ₂ a₂ x₂) {M : N W'} (hm : 0 < M) :
    ∃ H e, W'.sub H W'.omega ∧ W'.mem e b₂ ∧ IU11122.Small W' μ₂ e M.val ∧
      (∀ j y, W'.mem j H → W'.mem y i₂ →
        Window W' (R'.old F) (R'.old f) (R'.old V.one) j y y → W'.mem y e) ∧
      ∀ y, W.mem y i₁ → W.atPair a₁ x₁ y →
        ∃ j, V.mem j V.omega ∧ W'.mem (R'.old j) H ∧
          Window W (R.old F) (R.old f) (R.old V.one) (R.old j) y y := by
  obtain ⟨H,e,sub,me,small,inside,cover⟩ := slice_cover sp cs sq cube book eq rank hn
    dec dec' law pg ma hx hx' mx (IU11122.double_pos hm)
  obtain ⟨v,mv,sec⟩ := sections law.1.2.1.1 law.2.1 ma
  obtain ⟨u,hu,nu⟩ := null
  obtain rfl := section_eq hu (sec _ hx')
  have mu := (mv.2 _ hx').1
  have su : IU11122.Small W' μ₂ (W'.app v x₂) (M+M).val := by
    unfold IU11122.Small
    rw [nu]
    exact W'.laws.empty_spec _
  obtain ⟨a,m,un⟩ := IU11122.prefix_event_pair law.1.2.1.1 mu me
  exact ⟨H,a,sub,m,IU11122.small_cup law.1.2.1 mu me un hm su small,
    fun j y mj my h => (un y).mpr ((inside j y mj my h).imp_left
      (fun hit => (hu y).mpr ⟨my,hit⟩)),cover⟩

end
end IU11121.Spectra.FreshRows
