import IUPrinted15123ActualMixedExistentialClosureIsDisjointMaximalComponents
import IUPrinted15123ActualOrdinaryMixedHostNumberOneOrBooleanByProfile
import Mathlib.ModelTheory.ElementaryMaps

open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v
noncomputable section

variable {σ : Signature.{v}} {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]

def elementaryToOriginalHom
    (e : FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Y) : Hom σ X Y where
  toFun := e
  preserves o x := e.map_fun ⟨o,rfl⟩ x

variable {m : ℕ} (A : Fin m→Type u) [∀ i,AlgebraOf σ (A i)] [∀ i,Finite (A i)]

/-- The precise same-bound enlargement consumed from a single maximal
component. This is a separate obligation of the original single-generator
companion theorem, not a construction of models here. -/
def MaximalComponentsSameBoundEnlargement : Prop :=
  ∀ (p : MaximalProfileClasses (σ:=σ) A) (τ : Cardinal.{u}), Cardinal.aleph0 ≤ τ →
    ∀ (X : Type u) [AlgebraOf σ X], IsResidualOf σ (MaximalProfileBase (σ:=σ) A p) X → #X ≤ τ →
      ∃ (Y : Type u) (sY : AlgebraOf σ Y),
        @ProfileExistentiallyClosed σ (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A p) D) Y sY ∧
        #Y ≤ τ ∧ ∃ f : @Hom σ X Y _ sY, Function.Injective f.toFun

/-- The precise original model-completeness conclusion: the actual given
embedding transports every formula, rather than some replacement embedding. -/
def MaximalComponentsModelComplete : Prop :=
  ∀ (p : MaximalProfileClasses (σ:=σ) A) (X Y : Type u) [AlgebraOf σ X] [AlgebraOf σ Y],
    ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A p) D) X →
    ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A p) D) Y →
    ∀ (f : Hom σ X Y), Function.Injective f.toFun →
      ∃ e : FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Y,
        ∀ x, e x = f.toFun x

structure MixedECModel where
  Carrier : Type u
  [instAlgebra : AlgebraOf σ Carrier]
  closed : ProfileExistentiallyClosed (IsMixedResidual (σ:=σ) A) Carrier

attribute [instance] MixedECModel.instAlgebra

def MixedElementaryCoverFamily («λ» κ : Cardinal.{u}) {J : Type u} (H : J → MixedECModel (σ:=σ) A) : Prop :=
  (∀ j,#((H j).Carrier) ≤ κ) ∧
    ∀ (G : Type u) [AlgebraOf σ G], ProfileExistentiallyClosed (IsMixedResidual (σ:=σ) A) G → #G ≤ «λ» →
      ∃ j : J, Nonempty (FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage G (H j).Carrier)

def MixedElementaryHostCosts («λ» κ : Cardinal.{u}) : Set Cardinal.{u} :=
  {b | ∃ (J : Type u) (H : J → MixedECModel (σ:=σ) A), #J = b ∧ MixedElementaryCoverFamily (σ:=σ) A «λ» κ H}

private theorem mixed_same_bound_enlargement [Finite σ.Op]
    (hExt : MaximalComponentsSameBoundEnlargement (σ:=σ) A)
    (τ : Cardinal.{u}) (hτ : Cardinal.aleph0 ≤ τ) (X : Type u) [AlgebraOf σ X]
    (hX : IsMixedResidual (σ:=σ) A X) (hSize : #X ≤ τ) :
    ∃ Y : MixedECModel (σ:=σ) A, #Y.Carrier ≤ τ ∧
      ∃ f : Hom σ X Y.Carrier, Function.Injective f.toFun := by
  obtain ⟨p,hp⟩ := mixed_has_maximal_profile A hX
  obtain ⟨Y,sY,hY,hBound,f,hf⟩ := hExt p τ hτ X hp hSize
  let _ : AlgebraOf σ Y := sY
  have hM : ProfileExistentiallyClosed (IsMixedResidual (σ:=σ) A) Y :=
    (mixed_ec_iff_unique_maximal_component A Y).mpr
      ⟨p,hY,by
        intro q hq
        let idHom : Hom σ Y Y := { toFun := id, preserves := fun _ _ => rfl }
        exact no_embedding_between_distinct_maximal_components A hq hY.1 idHom
          (fun _ _ h => h)⟩
  exact ⟨{ Carrier := Y, instAlgebra := sY, closed := hM },hBound,f,hf⟩

theorem mixed_ec_embeddings_are_elementary [Finite σ.Op]
    (hMC : MaximalComponentsModelComplete (σ:=σ) A)
    (hX : ProfileExistentiallyClosed (IsMixedResidual (σ:=σ) A) X)
    (hY : ProfileExistentiallyClosed (IsMixedResidual (σ:=σ) A) Y)
    (f : Hom σ X Y) (hf : Function.Injective f.toFun) :
    ∃ e : FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Y, ∀ x, e x = f.toFun x := by
  obtain ⟨p,hp,_⟩ := (mixed_ec_iff_unique_maximal_component A X).mp hX
  obtain ⟨q,hq,_⟩ := (mixed_ec_iff_unique_maximal_component A Y).mp hY
  have heq := no_embedding_between_distinct_maximal_components A hp hq.1 f hf
  cases heq
  exact hMC p X Y hp hq f hf

/-- The two printed enlargements under the two independently prescribed
infinite bounds use identical roster types, hence preserve every attainable
cost, not just the infimum. Component companion existence is not claimed. -/
theorem mixed_elementary_costs_eq_ordinary_of_actual_component_companions [Finite σ.Op]
    (hExt : MaximalComponentsSameBoundEnlargement (σ:=σ) A) (hMC : MaximalComponentsModelComplete (σ:=σ) A)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    MixedElementaryHostCosts (σ:=σ) A «λ» κ = MixedResidualHostCosts (σ:=σ) A «λ» κ := by
  ext b
  constructor
  · rintro ⟨J,H,hJ,hH⟩
    let H' : J→MixedResidualCarrier (σ:=σ) A := fun j => { Carrier := (H j).Carrier, instAlgebra := (H j).instAlgebra, mixed := (H j).closed.1 }
    refine ⟨J,H',hJ,hH.1,?_⟩
    intro X _ hX hSize
    obtain ⟨X',hX',f,hf⟩ := mixed_same_bound_enlargement A hExt «λ» hlam X hX hSize
    obtain ⟨j,⟨e⟩⟩ := hH.2 X'.Carrier X'.closed hX'
    exact ⟨j,BooleanPower.compose (elementaryToOriginalHom e) f,e.injective.comp hf⟩
  · rintro ⟨J,H,hJ,hH⟩
    have hGood (j : J) : ∃ Y : MixedECModel (σ:=σ) A, #Y.Carrier ≤ κ ∧
        ∃ f : Hom σ (H j).Carrier Y.Carrier, Function.Injective f.toFun :=
      mixed_same_bound_enlargement A hExt κ (hlam.trans hlamκ) (H j).Carrier (H j).mixed (hH.1 j)
    let H' (j : J) : MixedECModel (σ:=σ) A := Classical.choose (hGood j)
    have hH' (j : J) : #(H' j).Carrier ≤ κ ∧
        ∃ f : Hom σ (H j).Carrier (H' j).Carrier, Function.Injective f.toFun :=
      Classical.choose_spec (hGood j)
    refine ⟨J,H',hJ,fun j=>(hH' j).1,?_⟩
    intro X _ hX hSize
    obtain ⟨j,f,hf⟩ := hH.2 X hX.1 hSize
    obtain ⟨g,hg⟩ := (hH' j).2
    obtain ⟨e,_⟩ := mixed_ec_embeddings_are_elementary A hMC hX (H' j).closed
      (BooleanPower.compose g f) (hg.comp hf)
    exact ⟨j,⟨e⟩⟩

theorem printed_mixed_elementary_host_number_15_12_3_of_actual_component_companions
    [Finite σ.Op] {T : Set (Equation σ)} (hA : ∀ i,ModelsEquations T (A i))
    (hT : EquationsCongruenceModular T (PUnit.{u+1}))
    (hExt : MaximalComponentsSameBoundEnlargement (σ:=σ) A) (hMC : MaximalComponentsModelComplete (σ:=σ) A)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    IsLeast (MixedElementaryHostCosts (σ:=σ) A «λ» κ)
      (Cardinal.sum (maximalProfilePrintedCost (σ:=σ) A «λ» κ)) := by
  rw [mixed_elementary_costs_eq_ordinary_of_actual_component_companions A hExt hMC «λ» κ hlam hlamκ]
  exact printed_mixed_ordinary_host_number_15_12_3 A hA hT «λ» κ hlam hlamκ

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
