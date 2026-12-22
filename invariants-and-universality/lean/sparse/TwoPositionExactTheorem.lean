module
public import TwoPositionSorted

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.TwoPosition

open RecordBank

/-- Edition VIII Theorem 17.5.2, with the countable and limit-stage
scale construction and both directions of the separate sorted
cardinal reduction. The layer class is the original single graph
on main and port sorts, not a family of independent level hosts. -/
theorem uni_val_D (α : Ordinal.{u}) (hs : (ℵ_ α).IsSingular)
    (hκ : (ℵ_ α).IsStrongLimit) (hχ : α.card + ℵ₀ < ℵ_ α) :
    ((ℵ_ α).ord.cof = ℵ₀ →
      (StrongReflection.cappedValencyNumber (ℵ_ α) = 1 ↔ EventuallyLocal (ℵ_ α)) ∧
      ∃ S : RecordBank.Scales (ULift.{u} ℕ), (∀ i, α.card + ℵ₀ < S.ν i) ∧
        (∀ i, S.t i < ℵ_ α) ∧ (⨆ i, S.t i) = ℵ_ α ∧
        StrongReflection.cappedValencyNumber (ℵ_ α) =
          rootLoss (ℵ_ α) (Order.cof (Sorted.Layered S (ℵ_ α)))) ∧
    (∀ W : PrintedScales α hs,
      (StrongReflection.cappedValencyNumber (ℵ_ α) = 1 ↔ EventuallyLocal (ℵ_ α)) ∧
      StrongReflection.cappedValencyNumber (ℵ_ α) =
        rootLoss (ℵ_ α) (Order.cof (Sorted.Layered (fromPrinted W) (ℵ_ α)))) := by
  have hχ0 : ℵ₀ ≤ α.card + ℵ₀ := le_add_self
  have h₂ : (2 : Cardinal.{u}) ^ (α.card + ℵ₀) ≤ ℵ_ α := (hκ.isStrongPrelimit hχ).le
  constructor
  · intro hω
    refine ⟨uni_val_D_omega α hs hκ hχ hω,?_⟩
    obtain ⟨c,hc,hcof⟩ := cofinal_nat hω
    let a := Order.succ (α.card + ℵ₀)
    have ha : ℵ₀ ≤ a := hχ0.trans (Order.le_succ _)
    have haκ : a < ℵ_ α := hκ.isSuccLimit.succ_lt hχ
    let S := natScales a c ha
    have hBounds : ∀ i, S.t i < ℵ_ α := natScales_below c ha haκ hκ hc
    have hcS : (⨆ i, S.t i) = ℵ_ α := natScales_cofinal c ha haκ hκ hc hcof
    refine ⟨S,fun i => (Order.lt_succ _).trans_le (natBase_ge a c i.down).1,hBounds,hcS,?_⟩
    exact Sorted.uni_val_sorted S hs hBounds hcS hχ0 hχ h₂ (by simpa using hχ0)
  · intro W
    refine ⟨uni_val_D_accumulation W hκ hχ,?_⟩
    let : Nonempty (ScaleIndex α) := ⟨idxZero (cof_scale_inf α hs)⟩
    exact Sorted.uni_val_sorted (fromPrinted W) hs W.below W.cofinal hχ0 hχ h₂
      ((Cardinal.mk_ord_toType _).trans_le (cof_scale_le_chi α hs))

#print axioms IU.Root.TwoPosition.uni_val_D

end IU.Root.TwoPosition
