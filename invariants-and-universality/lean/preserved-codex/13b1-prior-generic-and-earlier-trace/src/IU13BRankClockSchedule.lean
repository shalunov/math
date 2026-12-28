import IU13BRankClockRow

namespace IU13B1.RankClock
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}


variable {F₀ G₀ D₀ H₀ L₀ L N : M.obj}

open IU13B1.Clock IU13B2.Dyadic
variable {i₂ i₃ y₀ y₁ y₂ W₀ W₁ W₂ j₀ j₁ f₁ f₂ φ χ l τ ψ σ θ : M.obj}

def Lists (M : ZFCModel.{0}) (F f g : M.obj) :=
  ∀ i, M.mem i F → ∃ j, M.mem j M.omega ∧ M.app g j = M.app f i

theorem schedule (o : M.Ordinal κ) (wk : M.mem M.omega κ) (small : Count M F)
    (m₁ : M.Map f₁ F κ) (m₂ : M.Map f₂ F κ) :
    ∃ g, M.Map g M.omega κ ∧ M.InjOn g M.omega ∧ Lists M F f₁ g ∧ Lists M F f₂ g := by
  obtain ⟨Y,r₁⟩ := image_graph m₁
  obtain ⟨Z,r₂⟩ := image_graph m₂
  obtain ⟨s₁,c₁,h₁⟩ := r₁ small
  obtain ⟨s₂,c₂,h₂⟩ := r₂ small
  obtain ⟨U,c,h⟩ := Bank13B2.count_union c₁ c₂
  obtain ⟨W,w,q⟩ := Bank13B2.count_union (M.refl_bound M.omega) c
  have w' : M.sub M.omega W := fun _ e => (q _).mpr (.inl e)
  have sub : M.sub W κ := by
    intro y a
    rcases (q y).mp a with t|t
    · exact o.1 _ wk _ t
    exact ((h y).mp t).elim (s₁ _) (s₂ _)
  obtain ⟨g,m,i,e⟩ := ZFCModel.antisymm (sub_bound w') w
  refine ⟨g,widen m sub,i,?_,?_⟩
  · intro j hj
    exact e _ ((q _).mpr (.inr ((h _).mpr (.inl ((h₁ _).mpr ⟨j,hj,rfl⟩)))))
  intro j hj
  exact e _ ((q _).mpr (.inr ((h _).mpr (.inr ((h₂ _).mpr ⟨j,hj,rfl⟩)))))

end IU13B1.RankClock
