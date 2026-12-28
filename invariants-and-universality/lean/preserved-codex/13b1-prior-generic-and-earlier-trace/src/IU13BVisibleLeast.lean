import IU13BVisibleDescent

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

theorem least_present (w : words M F) (md : M.Map d F M.omega) (vx : valid M F d x)
    (fall : Falling M F d x κ f) (sub : M.sub B F) (hit : M.mem t B)
    (all : ∀ s, M.mem s B → present M d x s) :
    ∃ v, M.mem v B ∧ ∀ u, M.mem u B → ¬Before M M.omega u v := by
  classical
  by_contra! no
  have em : M.Map M.empty M.empty M.omega :=
    ⟨fun a h => (M.laws.empty_spec a h).elim,fun a h => (M.laws.empty_spec a h).elim⟩
  have e := (w _).mpr ⟨_,M.laws.infinity.1.1,em⟩
  have emp (a : M.obj) : M.sub M.empty a := fun i h => (M.laws.empty_spec i h).elim
  have first : Bad M M.omega B M.empty := by
    refine ⟨⟨_,hit,emp _⟩,?_⟩
    intro u hu _
    obtain ⟨a,l,g⟩ := no _ hu
    exact ⟨_,l,emp _,g⟩
  have good (s) (hs : M.mem s F) (bad : Bad M M.omega B s) : present M d x s := by
    obtain ⟨u,l,h⟩ := bad.1
    obtain ⟨a,v,k⟩ := all _ l
    have y := (md.2 _ hs).2
    exact ⟨_,y,vx _ _ _ _ hs (sub _ l) h y v k⟩
  obtain ⟨A,o⟩ := M.cut κ (push F (push f (push M.omega (M.env B))))
    (fun p => ∃ s, M.mem s (p 1) ∧ M.atPair (p 2) s (p 0) ∧ Bad M (p 3) (p 4) s)
    (by unfold Bad Before; int16410)
  change ∀ a, M.mem a A ↔ M.mem a κ ∧ ∃ s, M.mem s F ∧ M.atPair f s a ∧ Bad M M.omega B s at o
  have into (s) (hs : M.mem s F) (b : Bad M M.omega B s) : M.mem (M.app f s) A :=
    (o _).mpr ⟨(fall.1.2 _ hs).1,_,hs,(fall.1.2 _ hs).2,b⟩
  obtain ⟨i,hi,k⟩ := M.laws.foundation _ (nonempty_set (into _ e first))
  obtain ⟨_,s,hs,h,b⟩ := (o _).mp hi
  obtain ⟨v,hv,c,b'⟩ := next_bad w sub hs b
  obtain rfl := map_at fall.1 h
  exact k _ (fall.2 _ _ hs hv (good _ hs b) (good _ hv b') c) (into _ hv b')

end IU13B1.VisibleOrder
