import IU13BTowerMass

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


theorem collect (u : Ultra M κ μ) (i : M.mem β κ) (e : M.Map f β Y)
    (k : ∀ n, M.mem n β → Big M κ μ A g (M.app f n)) :
    ∃ X, M.mem X μ ∧ ∀ n, M.mem n β → ∀ a v, Rising M a κ X →
      M.Map v A κ → Change M a g v → M.mem v (M.app f n) := by
  obtain ⟨_,r⟩ := M.relate β μ (push f (push κ (push A (M.env g))))
    (fun t => ∃ R, M.atPair (t 2) (t 0) R ∧
      ∀ a v, Rising M a (t 3) (t 1) → M.Map v (t 4) (t 3) →
        Change M a (t 5) v → M.mem v R)
    (by unfold Rising Change; sets16410)
  change M.Rel β μ _ (fun i X => ∃ R, M.atPair f i R ∧
    ∀ a v, Rising M a κ X → M.Map v A κ → Change M a g v → M.mem v R) at r
  obtain ⟨b,l,t⟩ := select r (by
    intro n j
    obtain ⟨X,m,s⟩ := k _ j
    exact ⟨X,m,_,(e.2 _ j).2,s⟩)
  obtain ⟨X,m,x₀⟩ := u.complete _ _ i l
  refine ⟨X,m,?_⟩
  intro n j a v q s p
  obtain ⟨_,h,c⟩ := t _ j
  rw [map_at e h]
  exact c _ _ (q.weaken (x₀ _ j)) s p

theorem actual (o : M.Ordinal κ) (u : Ultra M κ μ) (w : M.Map f A κ)
    (r : Big M κ μ A f R) : ∃ v, M.Map v A κ ∧ M.mem v R := by
  obtain ⟨X,x₀,q⟩ := r
  obtain ⟨a,m⟩ := long o u x₀
  obtain ⟨v,h,k⟩ := compose w (widen m.1 (u.sets _ x₀))
  exact ⟨_,h,q _ _ m h k⟩

theorem merge (u : Ultra M κ μ) (r : Big M κ μ A f R) (s : Big M κ μ A f S)
    (v : ∀ y, M.Map y A κ → M.mem y R → M.mem y S → M.mem y T) :
    Big M κ μ A f T := by
  obtain ⟨X,x₀,q⟩ := r
  obtain ⟨Y,y₀,p⟩ := s
  obtain ⟨Z,b,c,d₀⟩ := u.inter _ _ x₀ y₀
  exact ⟨_,b,fun _ _ t m k => v _ m (q _ _ (t.weaken c) m k) (p _ _ (t.weaken d₀) m k)⟩

end IU13B1.Towers
