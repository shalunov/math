import IUPrinted15123ActualSameBoundOriginalLanguageLöwenheimSkolemCut
import IUPrinted15123ActualNativeLanguageStructureInverseAndHomRead
import IUPrinted15123ActualMixedElementaryAndOrdinaryHostCostTransfer

/-! Dock the original same-bound Skolem cut to actual native algebras.
The unrestricted companion extension and the actual axiomatization
are explicitly separate component-theorem inputs. -/

open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v
noncomputable section

variable {σ : Signature.{v}} {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]

theorem actual_existing_model_enlargement_shrinks [Finite σ.Op]
    (T : σ.actualFirstOrderLanguage.Theory) (hY : FirstOrder.Language.Theory.Model Y T)
    (f : Hom σ X Y) (hf : Function.Injective f.toFun)
    (τ : Cardinal.{u}) (hτ : Cardinal.aleph0 ≤ τ) (hX : #X ≤ τ) :
    ∃ (S : σ.actualFirstOrderLanguage.ElementarySubstructure Y) (aS : AlgebraOf σ S),
      @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage S
          (@actualFirstOrderStructure σ S aS) T ∧ #S ≤ τ ∧
        ∃ g : @Hom σ X S _ aS, Function.Injective g.toFun ∧
          ∀ x, (g.toFun x : Y) = f.toFun x := by
  obtain ⟨S,hSize,hModel,e,he⟩ := actual_original_embedding_same_bound_elementary_cut T hY f hf τ hτ hX
  let sX : σ.actualFirstOrderLanguage.Structure X := inferInstance
  let sS : σ.actualFirstOrderLanguage.Structure S := inferInstance
  let aS := actualAlgebraOfFirstOrderStructure sS
  have hModel' : @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage S
      (@actualFirstOrderStructure σ S aS) T := by
    rw [actualFirstOrderStructure_roundtrip sS]
    exact hModel
  have hx : actualAlgebraOfFirstOrderStructure sX = (inferInstance : AlgebraOf σ X) :=
    actualAlgebraOfFirstOrderStructure_roundtrip _
  have he' : ∃ g : @Hom σ X S (actualAlgebraOfFirstOrderStructure sX) aS,
      Function.Injective g.toFun ∧ ∀ x,(g.toFun x : Y) = f.toFun x :=
    ⟨actualAlgebraHomOfFirstOrderEmbedding sX sS e,
      actualAlgebraHomOfFirstOrderEmbedding_injective sX sS e,he⟩
  rw [hx] at he'
  exact ⟨S,aS,hModel',hSize,he'⟩

variable {m : ℕ} (A : Fin m→Type u) [∀ i,AlgebraOf σ (A i)] [∀ i,Finite (A i)]

/-- Unrestricted enlargement in the actual one-generator companion of
each maximal profile. No small model or already-composed mixed conclusion
appears among these inputs. -/
def MaximalComponentsUnrestrictedEnlargement
    (T : MaximalProfileClasses (σ:=σ) A → σ.actualFirstOrderLanguage.Theory) : Prop :=
  ∀ (q : MaximalProfileClasses (σ:=σ) A) (G : Type u) [AlgebraOf σ G],
    IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) G →
      ∃ (Y : Type u) (aY : AlgebraOf σ Y),
        @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage Y
            (@actualFirstOrderStructure σ Y aY) (T q) ∧
        ∃ f : @Hom σ G Y _ aY, Function.Injective f.toFun

theorem maximal_components_same_bound_of_actual_theories [Finite σ.Op]
    (T : MaximalProfileClasses (σ:=σ) A → σ.actualFirstOrderLanguage.Theory)
    (hT : ∀ (q : MaximalProfileClasses (σ:=σ) A) (G : Type u) [AlgebraOf σ G],
      FirstOrder.Language.Theory.Model G (T q) ↔
        ProfileExistentiallyClosed (σ:=σ) (fun D _ => IsResidualOf σ (MaximalProfileBase (σ:=σ) A q) D) G)
    (hExt : MaximalComponentsUnrestrictedEnlargement A T) :
    MaximalComponentsSameBoundEnlargement (σ:=σ) A := by
  intro q τ hτ G _ hG hGSize
  obtain ⟨Y,aY,hY,f,hf⟩ := hExt q G hG
  let _ : AlgebraOf σ Y := aY
  obtain ⟨S,aS,hS,hSize,g,hg,_⟩ := actual_existing_model_enlargement_shrinks
    (T q) hY f hf τ hτ hGSize
  let _ : AlgebraOf σ S := aS
  exact ⟨S,aS,(hT q S).mp hS,hSize,g,hg⟩

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
