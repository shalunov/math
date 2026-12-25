import IUPrinted15121ActualArbitraryAtomlessPowerTheoryModelEntersRealBooleanUltrapower
import IUPrinted15121ActualPowerElementaryFactorsThroughPrescribedLevelSubalgebra
import IUPrinted15121ActualSmallAtomlessSubalgebraContainingSpecifiedLevelSets
import IUPrinted15121ActualNonabelianBooleanPowerHostNumbers

/-! The original same-bound elementary enlargement inside the Boolean
germ of the one actual ultrapower. The prescribed levels all come from
the already-formed elementary map of the same G. -/

open Filter FirstOrder
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A B₀ G : Type u} [AlgebraOf σ A] [AlgebraOf σ G]
  [Finite A] [Nonempty A] [BooleanAlgebra B₀] [Nontrivial B₀]

/-- Keep the original germ and the original map. The new elementary
embedding factors that very map through the inclusion of a subalgebra
of the germ, not a new ultrapower or a separate presentation. -/
theorem actual_same_boolean_ultrapower_germ_elementary_shrink
    (U : Ultrafilter (G→BooleanPower B₀ A))
    (hAtom : ∀ b : Germ (U : Filter (G→BooleanPower B₀ A)) B₀,¬ IsAtom b)
    (e : G ↪ₑ[σ.actualFirstOrderLanguage]
      BooleanPower (Germ (U : Filter (G→BooleanPower B₀ A)) B₀) A)
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0≤κ) (hGκ : #G≤κ) :
    ∃ D : BooleanCarrier.{u}, #D.Carrier≤κ ∧ #(BooleanPower D.Carrier A)≤κ ∧
      (∀ b : D.Carrier,¬ IsAtom b) ∧
      ∃ (j : BoundedLatticeHom D.Carrier (Germ (U : Filter (G→BooleanPower B₀ A)) B₀)),
        Function.Injective j ∧
        ∃ e' : G ↪ₑ[σ.actualFirstOrderLanguage] BooleanPower D.Carrier A,
          ∀ x,(booleanPowerHomOfBooleanHom (σ:=σ) (A:=A) j).toFun (e' x)=e x := by
  let C := Germ (U : Filter (G→BooleanPower B₀ A)) B₀
  let _ : Nontrivial C := actualBooleanGerm_nontrivial (B:=B₀) (U : Filter (G→BooleanPower B₀ A))
  obtain ⟨D,bD,nD,hD,hDκ,j,hj,hRange⟩ := actualSmallAtomlessBooleanSubalgebraContaining
    hAtom (actualPowerLevelRoster e) κ hκ (actualPowerLevelRoster_card_le e κ hκ hGκ)
  let _ : BooleanAlgebra D := bD
  let _ : Nontrivial D := nD
  obtain ⟨e',he'⟩ := actual_elementary_power_factors_through_prescribed_atomless_levels
    j hj hD hAtom e hRange
  exact ⟨⟨D⟩,hDκ,booleanPower_card_le_infinite (A:=A) (C:=D) κ hκ hDκ,
    hD,j,hj,e',he'⟩

/-- The precise printed same-bound construction, still retaining the
actual ultrapower and the commutative factor as witnesses. -/
theorem actual_atomless_power_model_small_elementary_enlargement_on_same_germ
    (hB₀ : ∀ b : B₀,¬ IsAtom b)
    (hG : G ⊨ σ.actualFirstOrderLanguage.completeTheory (BooleanPower B₀ A))
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0≤κ) (hGκ : #G≤κ) :
    ∃ (U : Ultrafilter (G→BooleanPower B₀ A)),
      ∃ (e : G ↪ₑ[σ.actualFirstOrderLanguage]
          BooleanPower (Germ (U : Filter (G→BooleanPower B₀ A)) B₀) A),
        ∃ D : BooleanCarrier.{u}, #D.Carrier≤κ ∧ #(BooleanPower D.Carrier A)≤κ ∧
          (∀ b : D.Carrier,¬ IsAtom b) ∧
          ∃ (j : BoundedLatticeHom D.Carrier (Germ (U : Filter (G→BooleanPower B₀ A)) B₀)),
            Function.Injective j ∧
            ∃ e' : G ↪ₑ[σ.actualFirstOrderLanguage] BooleanPower D.Carrier A,
              ∀ x,(booleanPowerHomOfBooleanHom (σ:=σ) (A:=A) j).toFun (e' x)=e x := by
  obtain ⟨U,hAt,⟨e⟩⟩ := actual_atomless_power_theory_elementarily_embeds_in_boolean_ultrapower hB₀ hG
  exact ⟨U,e,actual_same_boolean_ultrapower_germ_elementary_shrink U hAt e κ hκ hGκ⟩

theorem actual_atomless_power_model_small_elementary_enlargement
    (hB₀ : ∀ b : B₀,¬ IsAtom b)
    (hG : G ⊨ σ.actualFirstOrderLanguage.completeTheory (BooleanPower B₀ A))
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0≤κ) (hGκ : #G≤κ) :
    ∃ D : BooleanCarrier.{u}, #D.Carrier≤κ ∧ #(BooleanPower D.Carrier A)≤κ ∧
      (∀ b : D.Carrier,¬ IsAtom b) ∧
      Nonempty (G ↪ₑ[σ.actualFirstOrderLanguage] BooleanPower D.Carrier A) := by
  obtain ⟨_,_,D,hDκ,hPκ,hAt,_,_,e',_⟩ :=
    actual_atomless_power_model_small_elementary_enlargement_on_same_germ hB₀ hG κ hκ hGκ
  exact ⟨D,hDκ,hPκ,hAt,⟨e'⟩⟩

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_atomless_power_model_small_elementary_enlargement_on_same_germ
