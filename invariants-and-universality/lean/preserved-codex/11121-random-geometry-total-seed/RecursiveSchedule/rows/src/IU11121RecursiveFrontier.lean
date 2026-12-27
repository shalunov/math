import IU11121RecursiveExceptional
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

open IU11121.Extension IU11121.Forcing IU16410.CohenRealization

def Prepared {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  PairStage R ∧ Restrictions R ∧ Reflections R ∧ SeparateRows R ∧
  (∃ i b μ p d ρ, Law W i b μ p d ρ) ∧
  ∀ i, Interval W.toSets i → ∃ F, Assigned R i F ∧
    ∀ b μ p d ρ, Law W i b μ p d ρ → Exceptional R i b μ p d ρ F

theorem prepared (old : Construction V k j x b c f g)
    (P : Presentation (randomOrder V.laws old.complete.2.2.2.1))
    {G : Set V.obj} (gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G)
    (stage : PairStage (randomOver old.complete P gen)) :
    Prepared (randomOver old.complete P gen) := by
  have avail := prescribed old P gen
  have refl := reflections stage.2.1 stage.2.2.1
  have sep := separate_rows stage.2.1 avail refl
  refine ⟨stage,avail,refl,sep,law _,?_⟩
  intro i int
  obtain ⟨F,af⟩ := assign stage.2.1 int
  exact ⟨F,af,fun _ _ _ _ _ h => exceptional sep h af⟩

theorem prepared_product (V : ZFCModel.{0}) [Countable V.obj] (k : V.obj) :
    ∃ j x b c f g, ∃ old : Construction V k j x b c f g,
      (∃ P : Presentation (randomOrder V.laws old.complete.2.2.2.1), ∃ G : Set V.obj,
        ∃ gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G,
          Countable (extension P gen).obj ∧ Prepared (randomOver old.complete P gen)) ∧
      ∀ P : Presentation (randomOrder V.laws old.complete.2.2.2.1), ∀ G : Set V.obj,
        ∀ gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G,
          Prepared (randomOver old.complete P gen) := by
  obtain ⟨_,_,_,_,_,_,old,⟨P,_,gen,cw,stage⟩,all⟩ := projected_product V k
  exact ⟨_,_,_,_,_,_,old,⟨P,_,gen,cw,prepared old P gen stage⟩,
    fun P _ gen => prepared old P gen (all P _ gen)⟩

/-- Internal plane and section transfer plus the support-assignment
part of the Carlson construction. This is not the three-model conclusion. -/
theorem supported_ground (cons : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧
      (V.InfiniteCard V.omega ∧ ¬ V.AtMost V.omegaOne V.omega) ∧
      (V.InfiniteCard V.omegaOne ∧ ¬ V.AtMost V.omegaTwo V.omegaOne) ∧
      ∀ k, ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W k, Prepared R := by
  obtain ⟨V,cv,first,second,_⟩ := recursive_ground cons
  refine ⟨V,cv,first,second,?_⟩
  intro k
  obtain ⟨_,_,_,_,_,_,old,⟨P,_,gen,cw,stage⟩,_⟩ := prepared_product V k
  exact ⟨_,cw,randomOver old.complete P gen,stage⟩

end
end IU11121.Spectra.Recursive
