import IUPrinted15123ActualFiniteExistentialProfileDiagram
import IUPrinted15121ActualPrimitiveAndExistentialBlockerFormulasInOriginalLanguage

namespace InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix

universe v
noncomputable section

variable {σ : Signature.{v}} {n m : ℕ}

theorem actualPrimitive_matrixFormula_isQF (p : ActualPrimitiveMatrix σ n m) :
    p.matrixFormula.IsQF := by
  unfold matrixFormula
  apply FirstOrder.Language.BoundedFormula.IsQF.inf
  · apply MixedProfiles.diagramInf_isQF
    intro q
    exact (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isQF
  · apply MixedProfiles.diagramInf_isQF
    intro q
    exact (FirstOrder.Language.BoundedFormula.IsAtomic.equal _ _).isQF.not

/-- The actual primitive formula of the Burris scheme is existential in
the stock syntactic sense; it can be reflected by full original EC. -/
theorem actualPrimitive_originalFormula_isExistential (p : ActualPrimitiveMatrix σ n m) :
    p.originalPrimitiveFormula.IsExistential := by
  unfold originalPrimitiveFormula FirstOrder.Language.Formula.iExs
  apply MixedProfiles.diagramExs_isExistential
  exact ((actualPrimitive_matrixFormula_isQF p).relabel _).isExistential

end
end InvariantsUniversality.ResidualDetector.ActualPrimitiveMatrix
