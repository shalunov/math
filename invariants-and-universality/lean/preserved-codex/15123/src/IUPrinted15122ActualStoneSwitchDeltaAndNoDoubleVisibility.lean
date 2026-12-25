import IUPrinted15122ActualVisibleClopenDisjointJoinFromModularKernel
import IUPrinted15122ActualCongruenceQuotientAlgebraAndAbelianTarget

open Set

namespace InvariantsUniversality.ResidualDetector.BooleanPower
open StonePoint Congruence

universe u v
noncomputable section

variable {σ : Signature.{v}} {A B C : Type u}
variable [AlgebraOf σ A] [BooleanAlgebra B] [BooleanAlgebra C]

theorem twoCell_baseline (b : B) (w : A) :
    (twoCell (σ := σ) b).toFun (w,w) = baselinePower (σ := σ) (B := B) w := by
  apply LocallyConstant.ext
  intro p
  change ((twoCell (σ := σ) b).toFun (w,w)) p = w
  rw [twoCell_apply]
  cases mask b p <;> rfl

/-- The two actual observations before any small quotient are
δ-related. This is the original square comparison, not a kernel
hypothesis on the ordinary embedding. -/
theorem actual_switch_observations_delta_related
    [IsModularLattice (Congruence σ (A × A))]
    (j : Hom σ (BooleanPower B A) (BooleanPower C A))
    (b : B) {z w : A} (hzw : (totalCommutator (σ := σ)).Rel z w) (p : StonePoint C) :
    (totalCommutator (σ := σ)).Rel
      (j.toFun (switchedPower (σ := σ) b z w) p) (j.toFun (baselinePower (σ := σ) w) p) := by
  let δ := totalCommutator (σ := σ) (A := A)
  let f := compose δ.quotientHom (compose (evalHom p) (compose j (twoCell b)))
  have e := f.kills_original_delta_square totalCommutator_quotient_abelian hzw (δ.refl w)
  apply (quotientHom_eq_iff δ _ _).mp
  change δ.quotientHom.toFun (j.toFun ((twoCell (σ := σ) b).toFun (z,w)) p) =
    δ.quotientHom.toFun (j.toFun (baselinePower (σ := σ) w) p)
  rw [←twoCell_baseline b w]
  exact e

private def swapActualFirstTwo : Hom σ (A × (A × A)) (A × (A × A)) where
  toFun x := (x.2.1,x.1,x.2.2)
  preserves _ _ := rfl

/-- The actual forbidden double visibility at a chosen small quotient.
The numerical hypothesis is precisely the minimizing-pair result for
the quotient's genuine cardinal, derived separately by the roster.
It is neither the non-overlap conclusion nor an independence oracle. -/
theorem actual_no_double_visibility
    [Finite A] [IsModularLattice (Congruence σ (A × (A × A)))]
    (j : Hom σ (BooleanPower B A) (BooleanPower C A))
    (θ : Congruence σ A) {b c : B} (hd : b ⊓ c = ⊥)
    {z w : A} (hzw : (totalCommutator (σ := σ)).Rel z w)
    (hmin : ∀ η : Congruence σ A, ¬ η.Rel z w →
      Nat.card (Quotient θ.coordinateSetoid) ≤ Nat.card (Quotient η.coordinateSetoid))
    (p : StonePoint C) :
    ¬ (p ∈ visible j θ.quotientHom b z w ∧ p ∈ visible j θ.quotientHom c z w) := by
  intro hp
  let H := Quotient θ.coordinateSetoid
  let _ : Finite H := Finite.of_surjective _ θ.quotientHom_surjective
  let h := observedThreeCell j θ.quotientHom b c p
  have he₁ : h.toFun (z,w,w) ≠ h.toFun (w,w,w) := by
    rw [observedThreeCell_apply, observedThreeCell_apply, threeCell_baseline, threeCell_first_only]
    exact hp.1
  have he₂ : h.toFun (w,z,w) ≠ h.toFun (w,w,w) := by
    rw [observedThreeCell_apply, observedThreeCell_apply, threeCell_baseline, threeCell_second_only hd]
    exact hp.2
  have hs₁ : Function.Surjective (fun a : A => h.toFun (a,w,w)) :=
    h.actual_coordinate_slice_surjective_of_minimal_quotient z w (w,w) he₁ hmin
  let g := compose h (swapActualFirstTwo (σ := σ) (A := A))
  have hs₂ : Function.Surjective (fun a : A => h.toFun (w,a,w)) :=
    g.actual_coordinate_slice_surjective_of_minimal_quotient z w (w,w) he₂ hmin
  have hAb : TermAbelian σ H := actual_two_onto_slices_target_abelian h w w w w hs₁ hs₂
  let δ := totalCommutator (σ := σ) (A := A)
  exact he₁ (h.kills_original_delta_cube hAb hzw (δ.refl w) (δ.refl w))

end
end InvariantsUniversality.ResidualDetector.BooleanPower

#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.actual_switch_observations_delta_related
#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.actual_no_double_visibility
