import IUPrinted15121ActualRobinsonNamedDiagramModelInOriginalUniverse
import IUPrinted15121ActualRobinsonModelCompletenessFromOneElementaryFactor
import IUPrinted15123ActualNativeSatisfactionAndElementaryMapRoundtrip

/-! The two actual embeddings out of the same named diagram. The old
embedding is elementary by the original elementary diagram; the larger
one preserves every original operation and distinct name. Their
pointwise factor equality reads the very same expanded constant. -/

open FirstOrder

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {X Y : Type u} [AlgebraOf σ X] [AlgebraOf σ Y]

private theorem actualRobinsonDiagram_old_mem (f : Hom σ X Y)
    (φ : (σ.actualFirstOrderLanguage[[X]]).Sentence)
    (hφ : φ ∈ σ.actualFirstOrderLanguage.elementaryDiagram X) :
    (σ.actualFirstOrderLanguage.lhomWithConstantsMap f.toFun).onSentence φ ∈
      actualRobinsonDiagram f :=
  Set.mem_iUnion.mpr ⟨(∅,∅),Or.inl ⟨φ,hφ,rfl⟩⟩

private theorem actualRobinsonDiagram_op_mem (f : Hom σ X Y)
    (q : ActualOriginalOpApplication σ Y) :
    actualOriginalOperationDiagramSentence q ∈ actualRobinsonDiagram f := by
  classical
  exact Set.mem_iUnion.mpr ⟨({q},∅),Or.inr (.inl ⟨q,by simp,rfl⟩)⟩

private theorem actualRobinsonDiagram_distinct_mem (f : Hom σ X Y)
    (q : ActualOriginalDistinctNames Y) :
    actualOriginalDistinctDiagramSentence σ q ∈ actualRobinsonDiagram f := by
  classical
  exact Set.mem_iUnion.mpr ⟨(∅,{q}),Or.inr (.inr ⟨q,by simp,rfl⟩)⟩

theorem actual_original_elementary_factor_from_named_diagram
    (T : σ.actualFirstOrderLanguage.Theory) (hX : X ⊨ T)
    (f : Hom σ X Y)
    (M : FirstOrder.Language.Theory.ModelType.{max v u,0,u} (actualRobinsonDiagram f)) :
    ∃ (Z : Type u) (aZ : AlgebraOf σ Z),
      @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage Z
          (@actualFirstOrderStructure σ Z aZ) T ∧
        ∃ (g : @Hom σ Y Z _ aZ), Function.Injective g.toFun ∧
          ∃ k : @FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Z
            (inferInstance : σ.actualFirstOrderLanguage.Structure X) (@actualFirstOrderStructure σ Z aZ),
          ∀ x,g.toFun (f.toFun x)=k x := by
  let L := σ.actualFirstOrderLanguage
  let s : L.Structure M := (L.lhomWithConstants Y).reduct M
  let s0 : L.Structure X := inferInstance
  let _ : L.Structure M := s
  let _ : (L.lhomWithConstants Y).IsExpansionOn M :=
    FirstOrder.Language.LHom.isExpansionOn_reduct (L.lhomWithConstants Y) M
  let _ : (L[[X]]).Structure M := (L.lhomWithConstantsMap f.toFun).reduct M
  let _ : (L.lhomWithConstantsMap f.toFun).IsExpansionOn M :=
    FirstOrder.Language.LHom.isExpansionOn_reduct (L.lhomWithConstantsMap f.toFun) M
  let _ : (L.lhomWithConstants X).IsExpansionOn M :=
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have hM : M ⊨ actualRobinsonDiagram f := inferInstance
  let _ : M ⊨ L.elementaryDiagram X := by
    constructor
    intro φ hφ
    exact (FirstOrder.Language.LHom.realize_onSentence M
      (L.lhomWithConstantsMap f.toFun) φ).mp
      (hM.realize_of_mem _ (actualRobinsonDiagram_old_mem f φ hφ))
  let k0 : @FirstOrder.Language.ElementaryEmbedding L X M s0 s :=
    FirstOrder.Language.ElementaryEmbedding.ofModelsElementaryDiagram L X M
  let aZ := actualAlgebraOfFirstOrderStructure s
  let g : @Hom σ Y M _ aZ :=
    { toFun := actualOriginalNamedValue σ
      preserves := by
        intro o a
        exact ((actualOriginalOperationDiagramSentence_read ⟨o,a⟩).mp
          (hM.realize_of_mem _ (actualRobinsonDiagram_op_mem f ⟨o,a⟩))).symm }
  have hg : Function.Injective g.toFun := by
    intro a b hab
    by_contra hn
    let q : ActualOriginalDistinctNames Y := ⟨(a,b),hn⟩
    exact ((actualOriginalDistinctDiagramSentence_read q).mp
      (hM.realize_of_mem _ (actualRobinsonDiagram_distinct_mem f q))) hab
  have hM_T : M ⊨ T := (k0.theory_model_iff T).mp hX
  have hMT := (actualNativeTheory_model_roundtrip s T).mpr hM_T
  let K := actualNativeElementaryEmbedding_roundtrip s0 s k0
  have hk :
      ∃ k : @FirstOrder.Language.ElementaryEmbedding L X M
        (actualFirstOrderStructureRebuilt s0) (actualFirstOrderStructureRebuilt s),
        ∀ x,g.toFun (f.toFun x)=k x := ⟨K,fun _=>rfl⟩
  rw [show actualFirstOrderStructureRebuilt s0 = s0 from actualFirstOrderStructure_roundtrip s0] at hk
  exact ⟨M,aZ,hMT,g,hg,hk⟩

/-- From actual primitive reflection between all T models the same
original T embeddings are elementary. No extra same-size or existing
elementary extension hypothesis is left. -/
theorem actual_original_model_complete_of_primitive_reflection [Finite σ.Op]
    (T : σ.actualFirstOrderLanguage.Theory)
    (hne : ∀ (D : Type u) [AlgebraOf σ D], D ⊨ T → Nonempty D)
    (reflect : ∀ (D E : Type u) [AlgebraOf σ D] [AlgebraOf σ E], D ⊨ T → E ⊨ T →
      ∀ (f : Hom σ D E), Function.Injective f.toFun →
      ∀ n m (φ : ActualPrimitiveMatrix σ n m) (a : Fin n→D),
        φ.originalPrimitiveFormula.Realize (f.toFun ∘ a) → φ.originalPrimitiveFormula.Realize a)
    (hX : X ⊨ T) (hY : Y ⊨ T) (f : Hom σ X Y) (hf : Function.Injective f.toFun) :
    ∃ k : σ.actualFirstOrderLanguage.ElementaryEmbedding X Y, ∀ x,k x = f.toFun x := by
  have hFactor : MixedProfiles.ActualElementaryExtensionFactorization T (PUnit.{u+1}) := by
    intro D E _ _ hD hE g hg
    let _ : Nonempty D := hne D hD
    let M := Classical.choice (actual_robinson_named_diagram_model_in_original_universe g hg
      (reflect D E hD hE g hg))
    exact actual_original_elementary_factor_from_named_diagram T hD g M
  exact ⟨MixedProfiles.actualElementaryEmbeddingOfFactorization T hFactor hX hY f hf,fun _=>rfl⟩

end
end InvariantsUniversality.ResidualDetector
