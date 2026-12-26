import IUPrintedCubicTest15101

/-! # Direct uses of Theorem 15.10.1

Test any individual extension, with independent universes for the input, host,
graph quotient and graph indices. Extract a finite-dimensional extension and
a finite graph. The layer maps are evaluated on arbitrary representatives.
-/

noncomputable section
namespace IUCubic
universe u v w q r

variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] (h : ClassLEThree L)

theorem tensor_on_representatives (χ : Module.Dual K (third K L)) (x y t : L) :
    let D := canonicalSplit K L h
    tensorEval D.β (tensorT D.β D.τ χ)
      ((derived K L).mkQ x) ((derived K L).mkQ y) ((derived K L).mkQ t) =
    χ (iter K L (comm K L x y) t) := by
  dsimp only
  rw [tensorEval_tensorT, canonical_T]

theorem any_host_test {H : Type w} [LieRing H] [LieAlgebra K H]
    {Q : Type q} [LieRing Q] [LieAlgebra K Q] {I E : Type r} (B : GraphBasis K Q I E)
    (π : H →ₗ⁅K⁆ Q) (onto : Function.Surjective π)
    (central : ∀ x, π x = 0 → ∀ y : H, ⁅x,y⁆ = 0)
    (f : L →ₗ⁅K⁆ H) (inj : Function.Injective f) :
    let D := canonicalSplit K L h
    ∀ χ : Module.Dual K (third K L), tensorT D.β D.τ χ ∈ tensorJ D.β :=
  (test_iff K L h).mpr
    (necessary _ (canonical_span_τ K L h) (B.extension π onto central) f inj)

include h in
/-- Both the whole extension and the quotient are finite dimensional.
    In particular the basis has finitely many vertices and edges. -/
theorem finite_graph_of_embedding (e : EmbedsOverGraph.{u,v,w,r} K L) :
    ∃ (H : Type (max u v)) (_ : LieRing H) (_ : LieAlgebra K H)
      (Q : Type (max u v)) (_ : LieRing Q) (_ : LieAlgebra K Q)
      (I E : Type) (_ : GraphBasis K Q I E) (π : H →ₗ⁅K⁆ Q) (f : L →ₗ⁅K⁆ H),
      FiniteDimensional K H ∧ FiniteDimensional K Q ∧ Finite I ∧ Finite E ∧
      Function.Surjective π ∧ (∀ x, π x = 0 → ∀ y : H, ⁅x,y⁆ = 0) ∧
      Function.Injective f := by
  obtain ⟨H, R, A, I, E, ⟨Q, S, C, B, π, onto, central⟩, hH, f, inj⟩ :=
    finite_of_test.{u,v,0,0} K L h (test_of_embedding K L h e)
  have hQ := FiniteDimensional.of_surjective π.toLinearMap onto
  have hi := B.b.linearIndependent.finite
  exact ⟨H, R, A, Q, S, C, I, E, B, π, f, hH, hQ,
    Finite.of_injective (Sum.inl : I → I ⊕ E) Sum.inl_injective,
    Finite.of_injective (Sum.inr : E → I ⊕ E) Sum.inr_injective, onto, central, inj⟩

end IUCubic
