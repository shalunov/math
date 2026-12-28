import IU13BVisibleAll

namespace IU13B1.VisibleOrder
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

open IU13B.ModelBT.Wadge.Projective.Candidate
variable {c m q' s' t' n' x' a' b' : M.obj}

structure Ordered (M : ZFCModel.{0}) (R : M.obj) : Prop where
  founded : Founded M R
  linear : ∀ i j, M.mem i M.omega → M.mem j M.omega → i ≠ j → M.atPair R i j ∨ M.atPair R j i
  trans : ∀ i j k, M.mem i M.omega → M.mem j M.omega → M.mem k M.omega →
    M.atPair R i j → M.atPair R j k → M.atPair R i k

theorem founded (w : words M F) (md : M.Map d F M.omega) (inj : M.InjOn d F) (onto : M.Onto d F M.omega)
    (vx : valid M F d x) (fall : Falling M F d x κ f) (c : Code M F d x R) : Ordered M R := by
  constructor
  · rintro D sub ⟨i,hi⟩
    obtain ⟨B,y⟩ := M.cut F (push d (M.env D))
      (fun p => ∃ i, M.atPair (p 1) (p 0) i ∧ M.mem i (p 2)) (by int16410)
    change ∀ v, M.mem v B ↔ M.mem v F ∧ ∃ i, M.atPair d v i ∧ M.mem i D at y
    obtain ⟨u,k,rfl⟩ := onto _ (sub _ hi)
    obtain ⟨v,hv,e⟩ := least_any w md vx fall (fun _ h => ((y _).mp h).1)
      ((y _).mpr ⟨k,_,(md.2 _ k).2,hi⟩)
    obtain ⟨j,_,edge,z⟩ := (y _).mp hv
    obtain rfl := map_at md edge
    refine ⟨_,z,?_⟩
    intro l hl a
    obtain ⟨t,m,rfl⟩ := onto _ (sub _ hl)
    exact e _ ((y _).mpr ⟨m,_,(md.2 _ m).2,hl⟩) ((c _ _ m j).mp a)
  · intro i j hi hj ne
    obtain ⟨u,h,rfl⟩ := onto _ hi
    obtain ⟨v,l,rfl⟩ := onto _ hj
    rw [c _ _ h l,c _ _ l h]
    exact prior_total w md inj h l fun eq => ne (congrArg (M.app d) eq)
  intro i j k hi hj hk
  obtain ⟨u,h,rfl⟩ := onto _ hi
  obtain ⟨v,l,rfl⟩ := onto _ hj
  obtain ⟨t,r,rfl⟩ := onto _ hk
  rw [c _ _ h l,c _ _ l r,c _ _ h r]
  exact prior_trans w md h l r

end IU13B1.VisibleOrder
