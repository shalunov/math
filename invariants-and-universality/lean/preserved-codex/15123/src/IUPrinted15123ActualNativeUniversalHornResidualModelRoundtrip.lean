import IUPrinted15123ActualNativeSatisfactionAndElementaryMapRoundtrip
import IUPrinted15121ActualNonemptyPowerResidualClassExactlyOriginalGraphHornTheory

namespace InvariantsUniversality.ResidualDetector

universe u v

variable {σ : Signature.{v}} {A X Y : Type u} [aAlg : AlgebraOf σ A] [Finite A] [Nonempty A]

/-- A stock model of the original universal Horn theory on the very same
carrier is an actual native residual algebra, and conversely. The theory
and the generator are not replaced by a fragment or by a larger carrier. -/
theorem actualOriginalHornModel_iff_nativeResidual
    (s : σ.actualFirstOrderLanguage.Structure X) :
    @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage X s (actualResidualHornTheory σ A) ↔
      @IsResidualOf σ A X aAlg (actualAlgebraOfFirstOrderStructure s) := by
  letI : AlgebraOf σ X := actualAlgebraOfFirstOrderStructure s
  have hNative :
      @FirstOrder.Language.Theory.Model σ.actualFirstOrderLanguage X
        (actualFirstOrderStructureRebuilt s) (actualResidualHornTheory σ A) ↔
        IsResidualOf σ A X :=
    ⟨fun h => models_actual_horn_implies_residual h, fun h => residual_models_actual_horn h⟩
  exact (actualNativeTheory_model_roundtrip s (actualResidualHornTheory σ A)).symm.trans hNative

/-- Preservation and reflection of the actual residual class along any
genuine elementary embedding in the same original operations language. -/
theorem actualNativeResidual_iff_of_originalElementaryEmbedding
    (s : σ.actualFirstOrderLanguage.Structure X) (t : σ.actualFirstOrderLanguage.Structure Y)
    (f : @FirstOrder.Language.ElementaryEmbedding σ.actualFirstOrderLanguage X Y s t) :
    @IsResidualOf σ A X aAlg (actualAlgebraOfFirstOrderStructure s) ↔
      @IsResidualOf σ A Y aAlg (actualAlgebraOfFirstOrderStructure t) :=
  (actualOriginalHornModel_iff_nativeResidual (A := A) s).symm.trans
    ((f.theory_model_iff (actualResidualHornTheory σ A)).trans
      (actualOriginalHornModel_iff_nativeResidual (A := A) t))

#print axioms actualOriginalHornModel_iff_nativeResidual
#print axioms actualNativeResidual_iff_of_originalElementaryEmbedding

end InvariantsUniversality.ResidualDetector
