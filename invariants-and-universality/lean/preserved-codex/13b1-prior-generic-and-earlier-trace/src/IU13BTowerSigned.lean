import IU13BTowerEvaluation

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


theorem signed (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (h : Woodin M δ) (y : Large.Measurable M κ)
    (a : Outcomes M F d k r s Q) (b : Outcomes M F d k s r J) (g : Grid M π) :
    Tables M κ π F d k r s Q J ∧
    ∀ γ, M.mem γ δ → ∃ α, M.mem γ α ∧ M.mem α δ ∧ Inaccessible M α ∧
      Tables M α π F d k r s Q J := by
  obtain ⟨⟨_,j,n,p,q⟩,z⟩ := retained w m inj wf c h y a b
  refine ⟨tables g m inj y.1.1 y.2.1 j n p q,?_⟩
  intro γ e
  obtain ⟨_,_,b₁,b₂,t,l,v,x₀,y₀⟩ := z γ e
  exact ⟨_,b₁,b₂,t,tables g m inj t.1.1 t.2.1 l v x₀ y₀⟩

theorem actual_tables (w : words M F) (m : M.Map d F M.omega) (inj : M.InjOn d F)
    (wf : WF M F d W) (c : complement M (M.power M.omega) W I)
    (h : Woodin M δ) (y : Large.Measurable M κ)
    (p : M.Product (M.power M.omega) (M.power M.omega) P)
    (a : M.sub A P) (cd : complement M P A D)
    (q : coded_payoff M P I A Q) (z : coded_payoff M P I D J)
    (l : SigmaTwo M A) (u : SigmaTwo M D) :
    ∃ π k r s, Grid M π ∧ Numbering M k ∧ real M r ∧ real M s ∧
      Defines M A (Hit M M.omega k r) ∧ Defines M D (Hit M M.omega k s) ∧
      Tables M κ π F d k r s Q J ∧
      ∀ γ, M.mem γ δ → ∃ α, M.mem γ α ∧ M.mem α δ ∧ Inaccessible M α ∧
        Tables M α π F d k r s Q J := by
  obtain ⟨π,g⟩ := IU13B2.Dyadic.Cross.grid_exists M
  obtain ⟨k,t⟩ := numbering M
  obtain ⟨r,hr,b⟩ := (sigma_codes t p).mp l
  obtain ⟨s,hs,e⟩ := (sigma_codes t p).mp u
  have j := outcomes w m wf c p a cd b e q
  have j₁ := outcomes w m wf c p (fun _ i => ((cd _).mp i).1) (reverse_complement a cd) e b z
  exact ⟨π,k,r,s,g,t,hr,hs,b,e,signed w m inj wf c h y j j₁ g⟩

end IU13B1.Towers
