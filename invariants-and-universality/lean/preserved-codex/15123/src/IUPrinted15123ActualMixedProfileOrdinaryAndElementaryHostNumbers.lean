import IUPrinted15123ActualMixedCompanionAssemblyAndHostNumber
import IUPrinted15121ActualNativeNonemptyCompanionExistsAndModelComplete
import IUPrinted15123ActualProfileRepresentativeIndependentCommutator

/-! Original §15.12.3, both numerical arms. The mixed theory uses the
actual single-generator companions on the same original signature.
No completeness hypothesis or assumed component extension remains. -/

open FirstOrder
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v
noncomputable section

variable {σ : Signature.{v}} {m : ℕ}
variable (A : Fin m→Type u) [∀ i,AlgebraOf σ (A i)] [∀ i,Finite (A i)] [∀ i,Nonempty (A i)]

private theorem actualMaximalProfileBase_nonempty (p : MaximalProfileClasses (σ:=σ) A) :
    Nonempty (MaximalProfileBase (σ:=σ) A p) :=
  ⟨fun i=>Classical.choice (inferInstance : Nonempty (A i.val))⟩

def actualPrintedMaximalComponentTheory (p : MaximalProfileClasses (σ:=σ) A) :
    σ.actualFirstOrderLanguage.Theory :=
  actualNativeNonemptyCompanionTheory σ (MaximalProfileBase (σ:=σ) A p)

def actualPrintedMixedCompanionTheory : σ.actualFirstOrderLanguage.Theory :=
  actualMixedCompanionOfComponentTheories A (actualPrintedMaximalComponentTheory (σ:=σ) A)

theorem actualPrintedMaximalComponentTheory_models_iff_ec [Finite σ.Op] :
    ActualComponentTheoriesAxiomatizeEC A (actualPrintedMaximalComponentTheory (σ:=σ) A) := by
  intro p G _
  let _ : Nonempty (MaximalProfileBase (σ:=σ) A p) := actualMaximalProfileBase_nonempty A p
  exact actual_native_companion_models_iff_ec (A:=MaximalProfileBase (σ:=σ) A p)

theorem actualPrintedMaximalComponentTheory_cofinal [Finite σ.Op] :
    MaximalComponentsUnrestrictedEnlargement A (actualPrintedMaximalComponentTheory (σ:=σ) A) := by
  intro p G _ hG
  let _ : Nonempty (MaximalProfileBase (σ:=σ) A p) := actualMaximalProfileBase_nonempty A p
  exact actual_native_companion_cofinal (A:=MaximalProfileBase (σ:=σ) A p) hG

theorem actualPrintedMaximalComponentTheory_model_complete [Finite σ.Op] :
    ActualComponentTheoriesModelComplete A (actualPrintedMaximalComponentTheory (σ:=σ) A) := by
  intro p X Y _ _ hX hY f
  let _ : Nonempty (MaximalProfileBase (σ:=σ) A p) := actualMaximalProfileBase_nonempty A p
  let aX : AlgebraOf σ X := inferInstance
  let aY : AlgebraOf σ Y := inferInstance
  let sX := @actualFirstOrderStructure σ X aX
  let sY := @actualFirstOrderStructure σ Y aY
  have hg :
      ∃ g : @Hom σ X Y (actualAlgebraOfFirstOrderStructure sX) (actualAlgebraOfFirstOrderStructure sY),
        Function.Injective g.toFun ∧ ∀ x,g.toFun x = f x :=
    ⟨actualAlgebraHomOfFirstOrderEmbedding sX sY f,
      actualAlgebraHomOfFirstOrderEmbedding_injective sX sY f,fun _=>rfl⟩
  rw [show actualAlgebraOfFirstOrderStructure sX = aX from actualAlgebraOfFirstOrderStructure_roundtrip aX,
      show actualAlgebraOfFirstOrderStructure sY = aY from actualAlgebraOfFirstOrderStructure_roundtrip aY] at hg
  obtain ⟨g,hg,hEq⟩ := hg
  obtain ⟨e,he⟩ := actual_native_companion_model_complete (A:=MaximalProfileBase (σ:=σ) A p)
    hX hY g hg
  exact ⟨e,fun x=>(he x).trans (hEq x)⟩

theorem actualPrintedMixedCompanionTheory_models_iff_ec [Finite σ.Op]
    (G : Type u) [AlgebraOf σ G] :
    G ⊨ actualPrintedMixedCompanionTheory (σ:=σ) A ↔
      ProfileExistentiallyClosed (IsMixedResidual (σ:=σ) A) G :=
  actualMixedCompanionOfComponentTheories_models_iff_ec A (actualPrintedMaximalComponentTheory (σ:=σ) A)
    (actualPrintedMaximalComponentTheory_models_iff_ec A) G

theorem actualPrintedMixedCompanionTheory_same_universal_consequences [Finite σ.Op]
    (φ : σ.actualFirstOrderLanguage.Sentence) (hφ : φ.IsUniversal) :
    (∀ (G : Type u) [AlgebraOf σ G], IsMixedResidual (σ:=σ) A G → G ⊨ φ) ↔
    (∀ (G : Type u) [AlgebraOf σ G], G ⊨ actualPrintedMixedCompanionTheory (σ:=σ) A → G ⊨ φ) :=
  actual_mixed_companion_same_universal_sentences A (actualPrintedMaximalComponentTheory (σ:=σ) A)
    (actualPrintedMaximalComponentTheory_models_iff_ec A)
    (actualPrintedMaximalComponentTheory_cofinal A) φ hφ

theorem actualPrintedMixedCompanionTheory_model_complete [Finite σ.Op]
    (X Y : Type u) [AlgebraOf σ X] [AlgebraOf σ Y]
    (hX : X ⊨ actualPrintedMixedCompanionTheory (σ:=σ) A) (hY : Y ⊨ actualPrintedMixedCompanionTheory (σ:=σ) A)
    (f : Hom σ X Y) (hf : Function.Injective f.toFun) :
    ∃ e : σ.actualFirstOrderLanguage.ElementaryEmbedding X Y,∀ x,e x=f.toFun x :=
  actual_mixed_companion_is_model_complete A (actualPrintedMaximalComponentTheory (σ:=σ) A)
    (actualPrintedMaximalComponentTheory_models_iff_ec A)
    (actualPrintedMaximalComponentTheory_model_complete A) X Y hX hY f hf

/-- Printed §15.12.3 (uni:mb:profiles), original nonempty powers,
independent guest and host bounds, all maximal classes, ordinary and
elementary arms. The separate optional empty-product remark is not part
of this nonempty-power theorem. -/
theorem printed_mixed_profile_host_numbers_15_12_3_exact [Finite σ.Op]
    {E : Set (Equation σ)} (hA : ∀ i,ModelsEquations E (A i))
    (hCM : EquationsCongruenceModular E (PUnit.{u+1}))
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    IsLeast (MixedResidualHostCosts (σ:=σ) A «λ» κ) (Cardinal.sum (maximalProfilePrintedCost (σ:=σ) A «λ» κ)) ∧
    IsLeast (MixedElementaryHostCosts (σ:=σ) A «λ» κ) (Cardinal.sum (maximalProfilePrintedCost (σ:=σ) A «λ» κ)) :=
  ⟨printed_mixed_ordinary_host_number_15_12_3 A hA hCM «λ» κ hlam hlamκ,
    printed_mixed_companion_host_number_15_12_3_of_single_generator_theorems
      A (actualPrintedMaximalComponentTheory (σ:=σ) A)
      (actualPrintedMaximalComponentTheory_models_iff_ec A)
      (actualPrintedMaximalComponentTheory_cofinal A)
      (actualPrintedMaximalComponentTheory_model_complete A) hA hCM «λ» κ hlam hlamκ⟩

end
end InvariantsUniversality.ResidualDetector.MixedProfiles

#print axioms InvariantsUniversality.ResidualDetector.MixedProfiles.printed_mixed_profile_host_numbers_15_12_3_exact
