import IU13BTowerGraph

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


/-- One increasing map meets the entire internal list of requirements. -/
theorem uniform (o : M.Ordinal κ) (u : Ultra M κ μ)
    (b : M.mem β κ) (l : M.Map i β (M.power F)) (d₀ : M.Map j β Y)
    (w₀ : ∀ n, M.mem n β → At M κ μ (M.app i n) f (M.app j n)) :
    ∃ a, Rising M a κ κ ∧ ∀ g, M.Map g F κ → Change M a f g →
      ∀ n, M.mem n β → ∃ p, M.Map p (M.app i n) κ ∧ M.sub p g ∧ M.mem p (M.app j n) := by
  obtain ⟨_,r⟩ := M.relate β μ (push i (push j (push κ (M.env f))))
    (fun t => ∃ A R h, M.atPair (t 2) (t 0) A ∧ M.atPair (t 3) (t 0) R ∧
      M.Map h A (t 4) ∧ M.sub h (t 5) ∧
      ∀ a v, Rising M a (t 4) (t 1) → M.Map v A (t 4) → Change M a h v → M.mem v R)
    (by unfold Rising Change; sets16410)
  change M.Rel β μ _ (fun n X => ∃ A R h, M.atPair i n A ∧ M.atPair j n R ∧ M.Map h A κ ∧
    M.sub h f ∧ ∀ a v, Rising M a κ X → M.Map v A κ → Change M a h v → M.mem v R) at r
  obtain ⟨w,z,t⟩ := select r (by
    intro n hn
    obtain ⟨h,m,s,X,x₀,y₀⟩ := w₀ _ hn
    exact ⟨X,x₀,_,_,_,(l.2 _ hn).2,(d₀.2 _ hn).2,m,s,y₀⟩)
  obtain ⟨X,x₀,x₁⟩ := u.complete _ _ b z
  obtain ⟨a,k⟩ := long o u x₀
  refine ⟨a,k.weaken (u.sets _ x₀),?_⟩
  intro g m p n hn
  obtain ⟨_,_,h,y₀,y₁,r₀,c,q⟩ := t _ hn
  obtain rfl := map_at l y₀
  obtain rfl := map_at d₀ y₁
  obtain ⟨v,m₁,t₀,k₀⟩ := restrict_change m p ((M.laws.power_spec _ _).mp (l.2 _ hn).1) r₀ c
  exact ⟨_,m₁,t₀,q a v (k.weaken (x₁ _ hn)) m₁ k₀⟩

end IU13B1.Towers
