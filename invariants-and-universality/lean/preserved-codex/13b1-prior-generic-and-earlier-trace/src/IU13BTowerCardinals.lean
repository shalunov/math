import IU13BTowerPlay

namespace IU13B1.Towers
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


/-- Simultaneous actual rank measures for the two payoffs, both above
the Woodin and at unboundedly many critical points below it. -/
theorem retained (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (h : Woodin M δ) (y : Large.Measurable M κ)
    (a : Outcomes M F d k r s Q) (b : Outcomes M F d k s r J) :
    (∃ μ, Ultra M κ μ ∧ Normal M κ μ ∧ Both M κ μ F d k r s Q ∧ Both M κ μ F d k s r J) ∧
    ∀ γ, M.mem γ δ → ∃ α ν, M.mem γ α ∧ M.mem α δ ∧ Inaccessible M α ∧
      Ultra M α ν ∧ Normal M α ν ∧ Both M α ν F d k r s Q ∧ Both M α ν F d k s r J := by
  obtain ⟨o,l,_,u⟩ := y
  obtain ⟨μ,j,n⟩ := normalization u l
  refine ⟨⟨_,j,n,both w m inj wf c o j n l a,both w m inj wf c o j n l b⟩,?_⟩
  intro γ e
  obtain ⟨α,ν,v₁,v₂,p,v₃,v₄,_⟩ := Derived.internal h e
  exact ⟨_,_,v₁,v₂,p,v₃,v₄,both w m inj wf c p.1 v₃ v₄ p.2.1 a,
    both w m inj wf c p.1 v₃ v₄ p.2.1 b⟩

end IU13B1.Towers
