import IU13BTowerJoint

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

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}


theorem given_codes (w : words M F) (m₀ : M.Map d F M.omega) (di : M.InjOn d F)
    (t : M.Onto d F M.omega) (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (h : Woodin M δ) (y : Large.Measurable M κ)
    (a : Outcomes M F d k r s Q) (b : Outcomes M F d k s r J) (g : Grid M π) :
    Joint M κ π F d k r s Q J ∧
    ∀ γ, M.mem γ δ → ∃ α, M.mem γ α ∧ M.mem α δ ∧ Inaccessible M α ∧
      Joint M α π F d k r s Q J := by
  obtain ⟨x₀,z⟩ := signed w m₀ di wf c h y a b g
  refine ⟨joint m₀ di t y.1.1 y.2.1 (systems m₀ di t y.1.1 y.2.1 x₀),?_⟩
  intro γ e
  obtain ⟨α,b₁,b₂,q,l⟩ := z _ e
  exact ⟨α,b₁,b₂,q,joint m₀ di t q.1.1 q.2.1 (systems m₀ di t q.1.1 q.2.1 l)⟩

theorem actual_joint (w : words M F) (m₀ : M.Map d F M.omega) (inj : M.InjOn d F)
    (onto : M.Onto d F M.omega)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (h : Woodin M δ) (y : Large.Measurable M κ)
    (p : M.Product (M.power M.omega) (M.power M.omega) P)
    (a : M.sub A P) (cd : complement M P A D)
    (q : coded_payoff M P I A Q) (z : coded_payoff M P I D J)
    (l : SigmaTwo M A) (u₀ : SigmaTwo M D) :
    ∃ π k r s, Grid M π ∧ Numbering M k ∧ real M r ∧ real M s ∧
      Defines M A (Hit M M.omega k r) ∧ Defines M D (Hit M M.omega k s) ∧
      Joint M κ π F d k r s Q J ∧
      ∀ γ, M.mem γ δ → ∃ α, M.mem γ α ∧ M.mem α δ ∧ Inaccessible M α ∧
        Joint M α π F d k r s Q J := by
  obtain ⟨π,k,r,s,g,t,hr,hs,b₀,e,u₁,v₀⟩ := actual_systems w m₀ inj onto wf c h y p a cd q z l u₀
  refine ⟨π,k,r,s,g,t,hr,hs,b₀,e,joint m₀ inj onto y.1.1 y.2.1 u₁,?_⟩
  intro γ hg
  obtain ⟨α,x₀,y₀,t₁,b₁⟩ := v₀ γ hg
  exact ⟨α,x₀,y₀,t₁,joint m₀ inj onto t₁.1.1 t₁.2.1 b₁⟩

end IU13B1.Towers
