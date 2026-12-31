import PureDonor.MeasureSigmaJoin
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace InvariantsAndUniversality.MeasureGeometry
section ExhaustiveOutput
variable {Ω : Type*} {m n : MeasurableSpace Ω}
variable (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]
/-- The raw charge obtained by taking the given measure on its base
events. Its ambient domain is not the extension sigma algebra. -/
def rawBaseMeasureCharge : FinitePositiveEventCharge (rawSigmaAlgebra m) where
  value U := μ U.1
  empty := measure_empty
  finite_univ := measure_ne_top _ _
  add_disjoint _U V h := measure_union h V.2
end ExhaustiveOutput

end InvariantsAndUniversality.MeasureGeometry
