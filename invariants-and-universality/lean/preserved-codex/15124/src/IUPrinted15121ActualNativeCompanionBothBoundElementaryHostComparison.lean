import IUPrinted15121ActualNativeNonemptyCompanionExistsAndModelComplete
import IUPrinted15123ActualComponentCardinalBoundsFromUnrestrictedCompanions
import IUPrinted15121ActualNativeElementaryModelHostCosts
import IUPrinted15121ActualBothOrdinaryHostNumbersAttained
import IUPrinted15123ActualNativeSatisfactionAndElementaryMapRoundtrip

/-! Printed §15.12.1(ii): the native single-generator companion has
exactly the same attainable elementary host costs as the original
residual class has ordinary costs, at the two independent bounds.
Every model and embedding is on the original first-order language. -/

open FirstOrder
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A : Type u} [AlgebraOf σ A] [Finite A] [Nonempty A]

local notation "𝕃" => σ.actualFirstOrderLanguage
local notation "𝕋" => actualNativeNonemptyCompanionTheory σ A

structure ActualBoundedNativeCompanionExtension
    (G : Type u) [AlgebraOf σ G] (κ : Cardinal.{u}) where
  Carrier : Type u
  [instAlgebra : AlgebraOf σ Carrier]
  [nonempty : Nonempty Carrier]
  models : @Language.Theory.Model 𝕃 Carrier
    (@actualFirstOrderStructure σ Carrier instAlgebra) 𝕋
  size_le : #Carrier≤κ
  inclusion : @Hom σ G Carrier _ instAlgebra
  inj : Function.Injective inclusion.toFun

attribute [instance] ActualBoundedNativeCompanionExtension.instAlgebra
attribute [instance] ActualBoundedNativeCompanionExtension.nonempty

namespace ActualBoundedNativeCompanionExtension

def asModel {G : Type u} [AlgebraOf σ G] {κ : Cardinal.{u}}
    (E : ActualBoundedNativeCompanionExtension (σ:=σ) (A:=A) G κ) :
    Language.Theory.ModelType.{v,0,u} 𝕋 where
  Carrier := E.Carrier
  struc := actualFirstOrderStructure
  is_model := E.models
  nonempty' := E.nonempty

end ActualBoundedNativeCompanionExtension

def actualBoundedNativeCompanionExtension [Finite σ.Op]
    (G : Type u) [AlgebraOf σ G] (hG : IsResidualOf σ A G) (κ : Cardinal.{u})
    (hκ : Cardinal.aleph0≤κ) (hGκ : #G≤κ) :
    ActualBoundedNativeCompanionExtension (σ:=σ) (A:=A) G κ :=
  Classical.choice (show Nonempty (ActualBoundedNativeCompanionExtension (σ:=σ) (A:=A) G κ) from by
    obtain ⟨Y,aY,hY,f,hf⟩ := actual_native_companion_cofinal hG
    let _ : AlgebraOf σ Y := aY
    obtain ⟨S,aS,hS,hSκ,g,hg,_⟩ :=
      MixedProfiles.actual_existing_model_enlargement_shrinks 𝕋 hY f hf κ hκ hGκ
    let _ : AlgebraOf σ S := aS
    have hSN : Nonempty S := ((actualNativeNonemptyCompanion_models_iff_residual_primitive
      (A:=A) (X:=S)).mp hS).2.2
    exact ⟨ActualBoundedNativeCompanionExtension.mk S (instAlgebra := aS) (nonempty := hSN) hS hSκ g hg⟩)

private def residualOfActualNativeCompanionModel
    (M : Language.Theory.ModelType.{v,0,u} 𝕋) : ResidualCarrier σ A where
  Carrier := M.Carrier
  instAlgebra := actualAlgebraOfFirstOrderStructure M.struc
  residual := by
    let _ : AlgebraOf σ M := actualAlgebraOfFirstOrderStructure M.struc
    have hM := (actualNativeTheory_model_roundtrip M.struc 𝕋).mpr M.is_model
    exact ((actualNativeNonemptyCompanion_models_iff_residual_primitive (A:=A) (X:=M)).mp hM).1

theorem actual_native_companion_elementary_costs_eq_residual [Finite σ.Op]
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0≤«λ») (hκ : Cardinal.aleph0≤κ) :
    ActualElementaryModelHostCosts 𝕋 «λ» κ = ResidualHostCosts (σ := σ) A «λ» κ := by
  ext b
  constructor
  · rintro ⟨I,H,hI,hSize,hHits⟩
    let K (i : I) : ResidualCarrier σ A := residualOfActualNativeCompanionModel (H i)
    refine ⟨I,K,hI,hSize,?_⟩
    intro G _ hG hGlam
    let E := actualBoundedNativeCompanionExtension G hG «λ» hlam hGlam
    have hElam : #E.asModel.Carrier≤«λ» := E.size_le
    obtain ⟨i,⟨e⟩⟩ := hHits E.asModel hElam
    have hRead :
        ∃ j : @Hom σ E.Carrier (K i).Carrier
          (actualAlgebraOfFirstOrderStructure E.asModel.struc) (K i).instAlgebra,
          Function.Injective j.toFun :=
      ⟨actualAlgebraHomOfFirstOrderElementaryEmbedding E.asModel.struc (H i).struc e,
        actualAlgebraHomOfFirstOrderElementaryEmbedding_injective E.asModel.struc (H i).struc e⟩
    erw [show actualAlgebraOfFirstOrderStructure E.asModel.struc = E.instAlgebra
      from actualAlgebraOfFirstOrderStructure_roundtrip E.instAlgebra] at hRead
    obtain ⟨j,hj⟩ := hRead
    exact ⟨i,BooleanPower.compose j E.inclusion,hj.comp E.inj⟩
  · rintro ⟨I,H,hI,hCover⟩
    let E (i : I) := actualBoundedNativeCompanionExtension
      (H i).Carrier (H i).residual κ hκ (hCover.1 i)
    let K (i : I) := (E i).asModel
    refine ⟨I,K,hI,fun i => (E i).size_le,?_⟩
    intro N hN
    let R := residualOfActualNativeCompanionModel N
    obtain ⟨i,f,hf⟩ := hCover.2 R.Carrier R.residual hN
    let _ : AlgebraOf σ N := R.instAlgebra
    have hNativeN := (actualNativeTheory_model_roundtrip N.struc 𝕋).mpr N.is_model
    obtain ⟨e,_⟩ := actual_native_companion_model_complete (A:=A) hNativeN (E i).models
      (BooleanPower.compose (E i).inclusion f) ((E i).inj.comp hf)
    have hOut : Nonempty (@Language.ElementaryEmbedding 𝕃 N (K i)
        (actualFirstOrderStructureRebuilt N.struc) (K i).struc) := ⟨e⟩
    rw [show actualFirstOrderStructureRebuilt N.struc = N.struc
      from actualFirstOrderStructure_roundtrip N.struc] at hOut
    exact ⟨i,hOut⟩

/-- The attained value is literally the same original numerical
one-or-Boolean value as both ordinary arms, not a new cardinal function. -/
theorem printed_native_companion_elementary_minimum_15_12_1 [Finite σ.Op]
    (T : Set (Equation σ)) (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0≤«λ») (hlamκ : «λ»≤κ) :
    IsLeast (ActualElementaryModelHostCosts 𝕋 «λ» κ) (printedOrdinaryHostNumber15121 (σ := σ) A «λ» κ) := by
  rw [actual_native_companion_elementary_costs_eq_residual «λ» κ hlam (hlam.trans hlamκ)]
  exact (printed_ordinary_host_numbers_15_12_1_of_original_modular_variety T hA hT «λ» κ hlam hlamκ).1

theorem printed_native_companion_elementary_host_number_15_12_1 [Finite σ.Op]
    (T : Set (Equation σ)) (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0≤«λ») (hlamκ : «λ»≤κ) :
    sInf (ActualElementaryModelHostCosts 𝕋 «λ» κ) = printedOrdinaryHostNumber15121 (σ := σ) A «λ» κ :=
  (printed_native_companion_elementary_minimum_15_12_1 T hA hT «λ» κ hlam hlamκ).csInf_eq

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_native_companion_elementary_costs_eq_residual
#print axioms InvariantsUniversality.ResidualDetector.printed_native_companion_elementary_minimum_15_12_1
