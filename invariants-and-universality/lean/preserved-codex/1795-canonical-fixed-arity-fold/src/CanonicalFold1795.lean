import OrdinaryTrace1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

open scoped Ordinal

/-- Same ordinary extension, same guarded forcing alternatives and
original one-arity comparison, now with canonical domains, an internal
order, transport of arguments and a uniform right-associated trace. -/
theorem canonical_fold_17_9_5 (k : ℕ) (hk : 2 ≤ k) :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let b := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase b (ℵ_ ω) ∧
        TraceBySets (regular (Add b)) b (ℵ_ ω) true k) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ TraceBySets (positive B) κ t false k) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧
        TraceBySets (regular (Add κ)) κ t true k) := by
  obtain ⟨jump,all⟩ := Images.one_arity_images_17_9_5.{u} k hk
  constructor
  · intro h
    obtain ⟨b,s⟩ := jump h
    exact ⟨b,traceBySets s⟩
  intro κ hκ hs hc
  obtain ⟨b,w,s⟩ := all κ hκ hs hc
  refine ⟨fun B _ h => ?_,w,traceBySets s⟩
  obtain ⟨a,t⟩ := b B h
  exact ⟨a,traceBySets t⟩

end IU1795.Ordinary.Canonical
end
