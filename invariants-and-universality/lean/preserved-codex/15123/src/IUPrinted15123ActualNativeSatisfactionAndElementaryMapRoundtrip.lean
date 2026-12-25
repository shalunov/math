import IUPrinted15123ActualNativeLanguageStructureInverseAndHomRead

namespace InvariantsUniversality.ResidualDetector

universe u v w

variable {σ : Signature.{v}} {X Y : Type u}

/-- The original first-order structure obtained by interpreting its
original algebra again, with exactly the same carrier and operations. -/
abbrev actualFirstOrderStructureRebuilt (s : σ.actualFirstOrderLanguage.Structure X) :
    σ.actualFirstOrderLanguage.Structure X :=
  @actualFirstOrderStructure σ X (actualAlgebraOfFirstOrderStructure s)

theorem actualNativeBoundedFormula_realize_roundtrip (s : σ.actualFirstOrderLanguage.Structure X)
    {V : Type w} {n : ℕ} (φ : σ.actualFirstOrderLanguage.BoundedFormula V n)
    (a : V → X) (x : Fin n → X) :
    @FirstOrder.Language.BoundedFormula.Realize σ.actualFirstOrderLanguage X
      (actualFirstOrderStructureRebuilt s) V n φ a x ↔
    @FirstOrder.Language.BoundedFormula.Realize σ.actualFirstOrderLanguage X s V n φ a x := by
  rw [show actualFirstOrderStructureRebuilt s = s from actualFirstOrderStructure_roundtrip s]

theorem actualNativeSentence_realize_roundtrip (s : σ.actualFirstOrderLanguage.Structure X)
    (φ : σ.actualFirstOrderLanguage.Sentence) :
    @FirstOrder.Language.Sentence.Realize σ.actualFirstOrderLanguage X
      (actualFirstOrderStructureRebuilt s) φ ↔
    @FirstOrder.Language.Sentence.Realize σ.actualFirstOrderLanguage X s φ := by
  rw [show actualFirstOrderStructureRebuilt s = s from actualFirstOrderStructure_roundtrip s]

theorem actualNativeTheory_model_roundtrip (s : σ.actualFirstOrderLanguage.Structure X)
    (T : σ.actualFirstOrderLanguage.Theory) :
    @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage X
      (actualFirstOrderStructureRebuilt s) T ↔
    @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage X s T := by
  rw [show actualFirstOrderStructureRebuilt s = s from actualFirstOrderStructure_roundtrip s]

/-- Transport genuine elementarity under the identity of both rebuilt
structures. The map of carriers is exactly the supplied original map. -/
def actualNativeElementaryEmbedding_roundtrip
    (s : σ.actualFirstOrderLanguage.Structure X) (t : σ.actualFirstOrderLanguage.Structure Y)
    (f : @FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Y s t) :
    @FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Y
      (actualFirstOrderStructureRebuilt s) (actualFirstOrderStructureRebuilt t) := by
  refine @FirstOrder.Language.ElementaryEmbedding.mk σ.actualFirstOrderLanguage X Y
    (actualFirstOrderStructureRebuilt s) (actualFirstOrderStructureRebuilt t) f.toFun ?_
  · intro n φ a
    rw [show actualFirstOrderStructureRebuilt s = s from actualFirstOrderStructure_roundtrip s,
      show actualFirstOrderStructureRebuilt t = t from actualFirstOrderStructure_roundtrip t]
    exact f.map_formula' φ a

theorem actualNativeElementaryEmbedding_roundtrip_apply
    (s : σ.actualFirstOrderLanguage.Structure X) (t : σ.actualFirstOrderLanguage.Structure Y)
    (f : @FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Y s t) (x : X) :
    @FirstOrder.Language.ElementaryEmbedding.toFun σ.actualFirstOrderLanguage X Y
      (actualFirstOrderStructureRebuilt s) (actualFirstOrderStructureRebuilt t)
      (actualNativeElementaryEmbedding_roundtrip s t f) x = f.toFun x :=
  rfl

def actualAlgebraHomOfFirstOrderElementaryEmbedding
    (s : σ.actualFirstOrderLanguage.Structure X) (t : σ.actualFirstOrderLanguage.Structure Y)
    (f : @FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Y s t) :
    @Hom σ X Y (actualAlgebraOfFirstOrderStructure s) (actualAlgebraOfFirstOrderStructure t) :=
  actualAlgebraHomOfFirstOrderEmbedding s t f.toEmbedding

theorem actualAlgebraHomOfFirstOrderElementaryEmbedding_injective
    (s : σ.actualFirstOrderLanguage.Structure X) (t : σ.actualFirstOrderLanguage.Structure Y)
    (f : @FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Y s t) :
    Function.Injective (@Hom.toFun σ X Y (actualAlgebraOfFirstOrderStructure s)
      (actualAlgebraOfFirstOrderStructure t) (actualAlgebraHomOfFirstOrderElementaryEmbedding s t f)) :=
  actualAlgebraHomOfFirstOrderEmbedding_injective s t f.toEmbedding

#print axioms actualNativeBoundedFormula_realize_roundtrip
#print axioms actualNativeTheory_model_roundtrip
#print axioms actualNativeElementaryEmbedding_roundtrip
#print axioms actualAlgebraHomOfFirstOrderElementaryEmbedding_injective

end InvariantsUniversality.ResidualDetector
