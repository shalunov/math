import IU13BTowerTargets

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


open Emb.Hierarchy

def BelowLevel (M : ZFCModel.{0}) (H x i : M.obj) :=
  ∃ t, M.atPair H i t ∧ M.sub x t

theorem ordinal_map (M : ZFCModel.{0}) (R : M.obj) :
    ∃ θ f, M.Ordinal θ ∧ M.Map f R θ ∧ ∀ x y, M.mem x R → M.mem y R → M.mem y x →
      M.mem (M.app f y) (M.app f x) := by
  obtain ⟨θ,o,_,e,v₀⟩ := rank_total M R
  obtain ⟨H,k,rfl⟩ := (last_iff o).mp e
  obtain ⟨_,h⟩ := k.1
  obtain ⟨_,r⟩ := M.relate R θ (M.env H)
    (fun t => BelowLevel M (t 2) (t 0) (t 1) ∧
      ∀ j, M.mem j (t 1) → ¬BelowLevel M (t 2) (t 0) j)
    (by unfold BelowLevel; sets16410)
  change M.Rel R θ _ (fun x i => BelowLevel M H x i ∧
    ∀ j, M.mem j i → ¬BelowLevel M H x j) at r
  obtain ⟨f,m₀,p⟩ := select r (by
    intro x hx
    obtain ⟨i,u₀,y⟩ := (k.2 _ (at_top M θ) _).mp (k.trans o (at_top M θ) _ v₀ _ hx)
    obtain ⟨C,q⟩ := M.cut θ (push H (M.env x))
      (fun s => BelowLevel M (s 1) (s 2) (s 0)) (by unfold BelowLevel; sets16410)
    change ∀ j, M.mem j C ↔ M.mem j θ ∧ BelowLevel M H x j at q
    obtain ⟨z,v,l⟩ := M.laws.foundation C (nonempty_set
      ((q _).mpr ⟨u₀,_,(h.2 _ (below_top u₀)).2,y⟩))
    obtain ⟨t,b⟩ := (q _).mp v
    exact ⟨z,t,b,fun _ a₀ b₁ => l _ a₀ ((q _).mpr ⟨o.1 _ t _ a₀,b₁⟩)⟩)
  refine ⟨θ,f,o,m₀,?_⟩
  intro x y hx hy yx
  obtain ⟨⟨_,q,t⟩,_⟩ := p _ hx
  obtain rfl := map_at h q
  obtain ⟨b,r₀,w₀⟩ := (k.2 _ (below_top (m₀.2 _ hx).1) _).mp (t _ yx)
  have u₀ := o.1 _ (m₀.2 _ hx).1 _ r₀
  rcases o.2.2 _ _ (m₀.2 _ hy).1 u₀ with z|z|z
  · rwa [z]
  · exact o.2.1 _ (m₀.2 _ hx).1 _ r₀ _ z
  exact ((p _ hy).2 b z ⟨_,(h.2 _ (below_top u₀)).2,w₀⟩).elim

end IU13B1.Towers
