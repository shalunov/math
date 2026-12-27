import ContinuumReading1795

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
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O : S.{u}}

open IU1637Cohen
open scoped Ordinal

/-- In the arbitrary extension κ is the size of the full internal power
set of ω. No initiality for the old θ is required in this clause. -/
theorem arbitraryGuest (w : BooleanCase B κ θ)
    (g : GuestBySets (positive B) κ θ false) :
    continuumTest B κ = Full.continuum B κ ∧
    continuumTest B κ ≤ statement B κ θ false := by
  have v : ∀ᶠ M in club, ∀ H : FilterOn M (Positive B), Evaluation (positive B) H κ θ :=
    w.2.mono fun _ t H => (t.2 H).1
  have a := countFromTest covers_positive v
  exact ⟨le_antisymm a (fullContinuum covers_positive v g),a.trans (fullGuest covers_positive v g)⟩

/-- Cohen forcing supplies the continuum and keeps the ground bound
initial. The value is taken in the regular opens of the actual Add poset. -/
theorem cohenGuest (w : IU1794.Extension.Internal.Ordinary.CohenCase κ θ)
    (g : GuestBySets (regular (Add κ)) κ θ true) :
    continuumTest (CohenAlgebra κ) κ = ⊤ ∧ statement (CohenAlgebra κ) κ θ true = ⊤ := by
  have v : ∀ᶠ M in club, ∀ H : FilterOn M (Add κ), Evaluation (regular (Add κ)) H κ θ :=
    w.2.mono fun _ t H => (t.2 H).1
  exact ⟨top_unique (fullContinuum covers_regular v g),top_unique (fullGuest covers_regular v g)⟩

/-- §17.9.5. Both Cohen extensions and the general extension satisfying
the partition count of §16.3.1. Every unbounded quantifier in the Boolean
sentence ranges over all hereditary names. The input list contains only
the underlying groups and topologies. The existential guest is chosen
outside universal quantification over the members of the list. -/
theorem forced_one_guest_17_9_5 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      let k := (ℵ_ ω₁ : Cardinal.{u})
      continuumTest (CohenAlgebra k) k = ⊤ ∧
      statement (CohenAlgebra k) k (ℵ_ ω) true = ⊤) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      let t := theta κ.ord.cof
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        continuumTest B κ = Full.continuum B κ ∧
        continuumTest B κ ≤ statement B κ t false) ∧
      continuumTest (CohenAlgebra κ) κ = ⊤ ∧
      statement (CohenAlgebra κ) κ t true = ⊤) := by
  obtain ⟨jump,all⟩ := ordinary_one_guest_17_9_5.{u}
  constructor
  · intro h
    exact cohenGuest (jump h).1 (jump h).2
  intro k hk hs hc
  obtain ⟨b,c,w⟩ := all k hk hs hc
  exact ⟨fun B _ h => arbitraryGuest (b B h).1 (b B h).2,cohenGuest c w⟩

end IU1795.Forcing
end
