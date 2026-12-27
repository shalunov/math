import BankExtensions1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

open scoped Ordinal

/-- A single internally chosen table graph over all realized finite arities
in each of the original ordinary extensions, for each given host list. -/
theorem ordinary_table_bank_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      IU1794.Extension.Internal.Ordinary.CohenCase k (ℵ_ ω) ∧
        BanksBySets (regular (Add k)) k (ℵ_ ω) true) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanCase B κ t ∧ BanksBySets (positive B) κ t false) ∧
      IU1794.Extension.Internal.Ordinary.CohenCase κ t ∧ BanksBySets (regular (Add κ)) κ t true) := by
  obtain ⟨jump,all⟩ := ordinary_weight_roster_17_9_5.{u}
  constructor
  · intro hg
    obtain ⟨hk,hs,hc,eq⟩ := gch_axes hg
    obtain ⟨a,w⟩ := jump hg
    exact ⟨a,banksBySets hk.aleph0_le (cohen_transfer hs hc)
      (eq ▸ hc.le.trans (mu_le_theta _)) a.1.2.2.2 w⟩
  intro κ hk hs hc
  obtain ⟨b,a,w⟩ := all κ hk hs hc
  have hb := hc.le.trans (mu_le_theta _)
  refine ⟨fun B _ h => ?_,a,banksBySets hk.aleph0_le (cohen_transfer hs hc) hb a.1.2.2.2 w⟩
  obtain ⟨u,z⟩ := b B h
  exact ⟨u,banksBySets hk.aleph0_le (result_of_count hk.aleph0_le h) hb u.1 z⟩

end IU1795.Ordinary.Transport
end
