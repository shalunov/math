import AbelianList1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Forcing
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary IU1795.Ordinary.Fourth IU1795.Ordinary.Weight
open IU1795.Ordinary.Normalize IU1795.Ordinary.Cauchy IU1795.Ordinary.Scalar
open IU1795.Ordinary.Banach IU1795.Ordinary.Density
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {κ θ : Cardinal.{u}}
  {s : Scene M B} {n : ℕ} {ρ : Assign S.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open IU1637Cohen
open scoped Ordinal

/-- All names, with a separate commutation conjunct inside each
elementary guest existential, including the Boolean case. -/
def abelianStatement (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u})
    (cohen : Bool) : B :=
  (Fml.printedAbelian cohen (.initial κ) (.initial θ) (.initial (2 ^ κ))).full

theorem abelianStatement_eq (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u})
    (cohen : Bool) : abelianStatement B κ θ cohen = statement B κ θ cohen := by
  unfold abelianStatement statement
  rw [Fml.printedAbelian_eq]

theorem gchCohenAbelian (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) :
    let k := (ℵ_ ω₁ : Cardinal.{u})
    continuumTest (CohenAlgebra k) k = ⊤ ∧
    abelianStatement (CohenAlgebra k) k (ℵ_ ω) true = ⊤ := by
  simpa only [abelianStatement_eq] using forced_one_guest_17_9_5.1 gch

theorem arbitraryAbelian (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (count : #(Index B (Color κ)) = κ) :
    continuumTest B κ = Full.continuum B κ ∧
    continuumTest B κ ≤ abelianStatement B κ (theta κ.ord.cof) false := by
  rw [abelianStatement_eq]
  exact (forced_one_guest_17_9_5.2 κ hk hs hc).1 B count

theorem singularCohenAbelian (hk : κ.IsSingular) (hs : κ.IsStrongLimit)
    (hc : ℵ₀ < κ.ord.cof) :
    continuumTest (CohenAlgebra κ) κ = ⊤ ∧
    abelianStatement (CohenAlgebra κ) κ (theta κ.ord.cof) true = ⊤ := by
  rw [abelianStatement_eq]
  exact (forced_one_guest_17_9_5.2 κ hk hs hc).2

/-- §17.9.5, One guest omitted by the whole list. Both Cohen
specializations and the arbitrary partition-count extension. -/
theorem forced_one_guest_abelian_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      continuumTest (CohenAlgebra k) k = ⊤ ∧
      abelianStatement (CohenAlgebra k) k (ℵ_ ω) true = ⊤) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        continuumTest B κ = Full.continuum B κ ∧
        continuumTest B κ ≤ abelianStatement B κ t false) ∧
      continuumTest (CohenAlgebra κ) κ = ⊤ ∧
      abelianStatement (CohenAlgebra κ) κ t true = ⊤) :=
  ⟨gchCohenAbelian,fun _ hk hs hc =>
    ⟨fun _ _ count => arbitraryAbelian hk hs hc count,singularCohenAbelian hk hs hc⟩⟩

end IU1795.Forcing
end
