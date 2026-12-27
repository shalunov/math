import IU11121RecursiveSlice
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {a₁ i₁ t₁ A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
         {a₂ i₂ t₂ A₂ B₂ C₂ x₂ y₂ v₂ : W'.obj}
variable {z₁ : W.obj} {z₂ : W'.obj}
variable {b₁ μ₁ p₁ d₁ ρ₁ r₁ T₁ U₁ s₁ f₁ e₁ : W.obj}
         {b₂ μ₂ p₂ d₂ ρ₂ r₂ T₂ s₂ f₂ e₂ : W'.obj}

theorem pruned_match (sq : ProdSet V.toSets V.omega V.omega Q)
    (cube : ProdSet V.toSets V.omega Q U)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (mx : Matches R R' Q x₁ x₂)
    (pr : Pruned W A₁ C₁ x₁ e₁) (pr' : Pruned W' A₂ C₂ x₂ e₂)
    (sub : W.sub e₁ (R.old Q)) (sub' : W'.sub e₂ (R'.old Q)) :
    Identical R R' Q U W.empty B₁ e₁ W'.empty B₂ e₂ := by
  refine ⟨match_empty _ _ _,eq.2.1,sub,sub',?_⟩
  intro z
  by_cases h : V.mem z Q
  · obtain ⟨a,b,_,_,rfl⟩ := (sq _).mp h
    rw [lift_ordered R,lift_ordered R']
    change W.atPair e₁ _ _ ↔ W'.atPair e₂ _ _
    rw [pr,pr',eq.2.2.edge]
    exact and_congr Iff.rfl (not_congr ⟨transfer_below cube eq.1 mx,
      transfer_below cube eq.1.symm mx.symm⟩)
  exact iff_of_false (fun m => h ((lift_mem R _ _).mp (sub _ m)))
    (fun m => h ((lift_mem R' _ _).mp (sub' _ m)))

theorem section_mass (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (law : Law W i₁ b₁ μ₁ p₁ d₁ ρ₁) (law' : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂)
    (prog : Program W i₁ (R.old Q) (R.old U) A₁ B₁ C₁)
    (prog' : Program W' i₂ (R'.old Q) (R'.old U) A₂ B₂ C₂)
    (hn : V.mem n V.omega)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (hx : W.mem x₁ i₁) (hx' : W'.mem x₂ i₂) (mx : Matches R R' Q x₁ x₂)
    (hs : W.mem s₁ b₁) (hs' : W'.mem s₂ b₂)
    (sec : SectionAt W.toSets i₁ a₁ x₁ s₁) (sec' : SectionAt W'.toSets i₂ a₂ x₂ s₂) :
    Matches R R' Q (W.app μ₁ s₁) (W'.app μ₂ s₂) := by
  have num := (old_num R _).mpr hn
  have num' := (old_num R' _).mpr hn
  by_cases off : Below W A₁ (R.old n) x₁
  · have off' := transfer_below cube eq.1 mx off
    rw [forced_empty num hx dec sec off,forced_empty num' hx' dec' sec' off',
      law.1.2.1.2.2.2.1,law'.1.2.1.2.2.2.1]
    exact match_empty _ _ _
  have on' : ¬ Below W' A₂ (R'.old n) x₂ := fun h =>
    off (transfer_below cube eq.1.symm mx.symm h)
  have h := lift_set_product R sq
  have h' := lift_set_product R' sq
  rw [lift_omega] at h h'
  obtain ⟨D,pr,pg⟩ := prune h prog x₁
  obtain ⟨D',pr',pg'⟩ := prune h' prog' x₂
  have same := pruned_match sq cube eq mx pr pr' pg.2.2.1 pg'.2.2.1
  obtain ⟨e,me,re,ev⟩ := law_second law hs
  obtain ⟨e',me',re',ev'⟩ := law_second law' hs'
  have read := slice_decode law.1.1 law.2.1 h prog dec num hx sec pr pg off re
  have read' := slice_decode law'.1.1 law'.2.1 h' prog' dec' num' hx' sec' pr' pg' on' re'
  rw [← ev,← ev']
  exact plane_mass sp cs sq same law law' pg pg' hn me me' read read'

end
end IU11121.Spectra.Recursive
