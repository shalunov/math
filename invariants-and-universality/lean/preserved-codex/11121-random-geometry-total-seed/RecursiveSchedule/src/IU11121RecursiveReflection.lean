import IU11121RecursiveSectionMass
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

/-- Code-only evaluation in the restriction. The plane measure and the
entire section-weight map there are obtained before quantifying over
points. The two cuts are compared at every ground rational. -/
def Reflected {V W W' : ZFCModel.{0}} {k l : V.obj}
    (R : RandomOver V W k) (S : RandomOver V W' l) (Q U n : V.obj)
    (i a A B C g w : W.obj) (I b μ p d ρ : W'.obj) :=
  ∃ A' B' C' a' f' g' w',
    Identical R S Q U A B C A' B' C' ∧ Program W' I (S.old Q) (S.old U) A' B' C' ∧
    Decodes W' I A' B' C' (S.old n) a' ∧ Weights W' I b μ p d ρ a' f' g' w' ∧
    Matches R S Q w w' ∧ (w = W.empty ↔ w' = W'.empty) ∧
    (∀ x', W'.mem x' I → ∃ x, W.mem x i ∧ Matches R S Q x x') ∧
    ∀ x x', W.mem x i → Matches R S Q x x' →
      W'.mem x' I ∧ Matches R S Q (W.app g x) (W'.app g' x') ∧
      (W.app g x = W.empty ↔ W'.app g' x' = W'.empty) ∧
      ∀ y y', W.mem y i → Matches R S Q y y' →
        ((W.atPair a x y ↔ W'.atPair a' x' y') ∧
          (W.atPair a x y ↔ W'.mem y' (W'.app f' x')))

theorem reflect {g₁ w₁ : W.obj}
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (hn : V.mem n V.omega)
    (wt : Weights W i₁ b₁ μ₁ p₁ d₁ ρ₁ a₁ f₁ g₁ w₁)
    (prog : Program W i₁ (R.old Q) (R.old U) A₁ B₁ C₁)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (h : Supported R s Q U A₁ B₁ C₁)
    (sp : Subproduct R R' p) (ss : V.sub s R'.bits) (cs : CodeSupport R')
    (law' : Law W' i₂ b₂ μ₂ p₂ d₂ ρ₂) :
    Reflected R R' Q U n i₁ a₁ A₁ B₁ C₁ g₁ w₁ i₂ b₂ μ₂ p₂ d₂ ρ₂ := by
  obtain ⟨A,B,C,a,f,g,w,eq,pg,ev,wt',raisePt,test⟩ :=
    output sq cube hn wt.1.1.1.1 prog dec h sp ss cs law'
  have mw : Matches R R' Q w₁ w := by
    rw [wt.2.2.2.2.2.1,wt'.2.2.2.2.2.1]
    exact plane_mass sp cs sq eq wt.1 law' prog pg hn wt.2.1 wt'.2.1 dec ev
  refine ⟨A,B,C,a,f,g,w,eq,pg,ev,wt',mw,null_iff mw,raisePt,?_⟩
  intro x x' hx mx
  have hx' := mx.inside wt.1.1.1.1 law'.1.1.1 hx
  have sec := wt.2.2.2.2.1 _ hx
  have sec' := wt'.2.2.2.2.1 _ hx'
  have mg : Matches R R' Q (W.app g₁ x) (W'.app g x') := by
    rw [sec.2.1,sec'.2.1]
    exact section_mass sp cs sq cube eq wt.1 law' prog pg hn dec ev hx hx' mx
      (wt.2.2.1.2 _ hx).1 (wt'.2.2.1.2 _ hx').1 sec.1 sec'.1
  exact ⟨hx',mg,null_iff mg,fun _ _ hy my => test _ _ _ _ hx hy mx my⟩

end
end IU11121.Spectra.Recursive
