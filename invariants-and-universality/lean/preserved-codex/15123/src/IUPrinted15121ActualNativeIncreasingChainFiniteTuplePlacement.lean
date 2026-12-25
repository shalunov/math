import IUPrinted15121ActualNativeResidualIncreasingChainDirectLimit

open scoped FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v w

variable {σ : Signature.{v}} (G : ℕ → Type u) [∀ n, AlgebraOf σ (G n)]
variable (step : ∀ n : ℕ, G n ↪[σ.actualFirstOrderLanguage] G (n+1))
attribute [local instance] actualNativeResidualChainAlgebra
attribute [local instance high] FirstOrder.Language.DirectLimit.instStructureDirectLimit

/-- An entire finite parameter tuple in the actual direct limit already
comes from a single stage. This is equality of the tuple on the same
carrier, and also applies to the empty parameter tuple. -/
theorem actualNativeResidualChainInclusion_finite_tuple {V : Type w} [Finite V]
    (a : V → actualNativeResidualChainCarrier G step) :
    ∃ (i : ℕ) (b : V → G i), (actualNativeResidualChainInclusion G step i).toFun ∘ b = a := by
  obtain ⟨i, b, h⟩ :=
    FirstOrder.Language.DirectLimit.exists_quotient_mk'_sigma_mk'_eq G
      (FirstOrder.Language.DirectedSystem.natLERec step) a
  exact ⟨i, b, funext (fun j => (congrFun h j).symm)⟩

/-- Adjacent-stage passage does not change any of the old parameters viewed
in the real limit. The new witness search can use the very next stage. -/
theorem actualNativeResidualChainInclusion_same_tuple_at_next {V : Type w}
    (i : ℕ) (b : V → G i) :
    (actualNativeResidualChainInclusion G step (i+1)).toFun ∘ (fun j => step i (b j)) =
      (actualNativeResidualChainInclusion G step i).toFun ∘ b :=
  funext fun j => actualNativeResidualChainInclusion_step_coherent G step i (b j)

theorem actualNativeResidualChainInclusion_finite_tuple_with_next {V : Type w} [Finite V]
    (a : V → actualNativeResidualChainCarrier G step) :
    ∃ (i : ℕ) (b : V → G i),
      (actualNativeResidualChainInclusion G step i).toFun ∘ b = a ∧
      (actualNativeResidualChainInclusion G step (i+1)).toFun ∘ (fun j => step i (b j)) = a := by
  obtain ⟨i, b, h⟩ := actualNativeResidualChainInclusion_finite_tuple G step a
  exact ⟨i, b, h, (actualNativeResidualChainInclusion_same_tuple_at_next G step i b).trans h⟩

#print axioms actualNativeResidualChainInclusion_finite_tuple_with_next

end InvariantsUniversality.ResidualDetector
