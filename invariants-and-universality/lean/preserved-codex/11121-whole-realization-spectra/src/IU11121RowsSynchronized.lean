import IU11121RowsConfined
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

variable {a₁ i₁ b₁ μ₁ p₁ d₁ ρ₁ U' s₁ F₁ c₁ f₁ g₁ l₁ b₀ : W.obj} {c₀ f₀ : V.obj}
variable (R : RandomOver V W V.omegaTwo) (P₀ : Data V R.bits R.space R.events c₀ f₀ R.ν)

include P₀

theorem synchronized_bounds (P : Data V j x b c f g)
    (ps : PlaneSample V j x b g i B μ t D z ρ) (law : Law V i B μ t D ρ)
    (arr : ArrayBit R U') (refl : Reflections R)
    (gch : V.GCH) (one : R.old V.omegaOne = W.omegaOne)
    (two : R.old V.omegaTwo = W.omegaTwo)
    (lawW : Law W i₁ b₁ μ₁ p₁ d₁ ρ₁) (Q : Data W W.omega x₁ b₀ c₁ f₁ g₁)
    (rank : Ranks W x₁ b₀ g₁ l₁) (unit : OpenUnit W (W.app g₁ x₁) i₁)
    (mf : W.Map F₁ i₁ i₁) (blocked : BlockedSampler W i₁ b₁ μ₁ p₁ d₁ ρ₁ F₁ s₁)
    (en : IU11122.Enumerated V L) (sm : V.AtMost C V.omega) :
    ∃ d, V.mem d V.omegaTwo ∧ V.mem V.omega d ∧
      ∀ A E u, V.mem A (V.power C) → V.mem E (V.power V.omega) →
        V.Map u V.omega R.bits → Permitted V V.omega j d E u →
        ∀ h, V.Map h j R.bits → V.InjOn h j → OffRows V j h d →
          ¬ Clash W W.empty W.one W.omega x₁ l₁ U' s₁ F₁
            (R.old L) (R.old A) (R.old u) (R.old E) (R.old h) := by
  have cw := next_inf (V := V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  obtain ⟨H,old⟩ := injections V j R.bits
  obtain ⟨d,md,low,all⟩ := confine R gch one two sm j x₁ l₁ U' s₁ F₁ (R.old L) (R.old H) (by
    rintro a b _ ⟨A,E,u,sp,_,_,mu,perm⟩
    have ok : Routing V j u E := fun _ mn => (perm _ _ mn (mu.2 _ mn).2).1
    obtain ⟨y,my,ex⟩ := preclude R P₀ P ps law arr refl cw V.laws.omegaTwo_spec
      lawW Q rank unit mf blocked en old mu ok A
    exact ⟨y,my,_,_,_,split_old R sp,ex⟩)
  refine ⟨d,md,low,?_⟩
  intro A E u mA mE mu perm h mh ih off
  have sp : SplitRecipe V (V.ordered (V.ordered A E) u) A E u := ⟨_,rfl,rfl⟩
  obtain ⟨y,my,A',E',u',sp',ev⟩ := all _ ⟨A,E,u,sp,mA,mE,mu,perm⟩
  obtain ⟨rfl,rfl,rfl⟩ := split_unique (split_old R sp) sp'
  have od := ord_mem W.laws.omegaTwo_spec.1.1 (two ▸ (lift_mem R _ _).mpr md)
  exact ev _ ((lift_mem R _ _).mpr ((old _).mpr ⟨mh,ih⟩)) (fun _ _ m _ _ r =>
    (carry_clear R mh).mpr off _ _ m _ _ (od.1 _ my _ r))

end
end IU11121.Spectra.FreshRows
