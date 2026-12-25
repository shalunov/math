import IUPrinted15121ActualPrimePowerBasisLiftWithDistinguishedOne
import IUPrinted15121ActualBooleanPowerFunctorialEmbeddingAndFiniteHostLift
import Mathlib.SetTheory.Cardinal.Finsupp

open Module Set
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

universe u
noncomputable section

variable {B I : Type u} [BooleanAlgebra B]

/-- The actual clopen indicator functions give distinct coefficient
functions for distinct Boolean elements. -/
theorem clopen_indicators_injective (R : Type) [MulZeroOneClass R] [Nontrivial R] :
    Function.Injective (fun b : B => LocallyConstant.charFn R (StonePoint.basic_clopen b)) := by
  intro b c eq
  have he := LocallyConstant.charFn_inj R (StonePoint.basic_clopen b) (StonePoint.basic_clopen c) eq
  have bc : StonePoint.basic b ⊆ StonePoint.basic c := fun _ hp => he ▸ hp
  have cb : StonePoint.basic c ⊆ StonePoint.basic b := fun _ hp => he.symm ▸ hp
  exact le_antisymm (StonePoint.basic_subset_iff.1 bc) (StonePoint.basic_subset_iff.1 cb)

/-- Its cardinal is exactly that of the Boolean base when the latter
is infinite. Finite-value fiber codes and actual characteristic
functions prove both cardinal inequalities. -/
theorem coefficient_space_card_eq_infinite (R : Type) [MulZeroOneClass R] [Nontrivial R] [Finite R]
    (hB : Cardinal.aleph0 ≤ #B) :
    #(LocallyConstant (StonePoint B) R) = #B := by
  apply le_antisymm _ (Cardinal.mk_le_of_injective (clopen_indicators_injective R))
  let upward (f : LocallyConstant (StonePoint B) R) : BooleanPower B (ULift.{u} R) := f.map ULift.up
  have hinj : Function.Injective upward := by
    intro f g h
    apply LocallyConstant.ext
    intro x
    exact congrArg (fun l : BooleanPower B (ULift.{u} R) => (l x).down) h
  exact (Cardinal.mk_le_of_injective hinj).trans (booleanPower_card_le_infinite #B hB le_rfl)

/-- Every basis of the actual coefficient space over a finite
nontrivial ring has the same cardinal #B at infinite B. In particular
the indices agree across the actual prime-power factors. -/
theorem coefficient_basis_card_eq_infinite (R : Type) [CommRing R] [Nontrivial R] [Finite R]
    (hB : Cardinal.aleph0 ≤ #B) (b : Basis I R (LocallyConstant (StonePoint B) R)) :
    #I = #B := by
  have hM := coefficient_space_card_eq_infinite R hB
  have hI : Infinite I := by
    apply not_finite_iff_infinite.1
    intro h
    let _ : Finite I := h
    let e := b.repr.toEquiv.trans Finsupp.equivFunOnFinite
    have hfin : Finite (LocallyConstant (StonePoint B) R) := Finite.of_injective e e.injective
    exact (not_lt_of_ge (hM.symm ▸ hB)) (Cardinal.mk_lt_aleph0_iff.2 hfin)
  let _ : Infinite I := hI
  have hR : Cardinal.lift.{u} #R ≤ #I := by
    exact (Cardinal.lift_le_aleph0.2 ((Cardinal.mk_lt_aleph0 (α := R)).le)).trans
      (Cardinal.aleph0_le_mk I)
  calc
    #I = #(I →₀ R) := by
      rw [Cardinal.mk_finsupp_lift_of_infinite,Cardinal.lift_uzero,max_eq_left hR]
    _ = #(LocallyConstant (StonePoint B) R) := Cardinal.mk_congr b.repr.toEquiv.symm
    _ = #B := hM

end
end InvariantsUniversality.ResidualDetector.ActualAffineCoefficient

#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.coefficient_space_card_eq_infinite
#print axioms InvariantsUniversality.ResidualDetector.ActualAffineCoefficient.coefficient_basis_card_eq_infinite
