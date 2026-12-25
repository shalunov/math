module
public import IU1183WeakStar
@[expose] public section
open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped symmDiff ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open ProbabilityAlgebra
variable {M : Type*} [CompleteBooleanAlgebra M] [MetricSpace M] [ProbabilityAlgebra M]
variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω} {I : Type*}

attribute [local instance] stoneBorel stoneBorelSpace
variable {m : FinitePositiveEventCharge A} {h : A.events ⊆ B.events}

theorem continuous_stone_law :
    Continuous (fun x : WeakBoundary m h => rawChargeRadon x.law) := by
  let K := compactRadonLiftSet (rawStoneRestrict A h) (stoneLaw m)
  let : (stoneLaw m).Regular := (rawChargeRadon m).2
  let : CompactSpace K := isCompact_iff_compactSpace.mp (compactRadonLiftSet_isCompact _ _)
  let test (ν : K) (E : B.Event) := ((ν.1.1 : Measure (RawStoneSpace B))).real (rawStoneHat B E)
  have ct : Continuous test := continuous_pi fun E =>
    (rawStone_continuous_hatValue E).comp continuous_subtype_val
  have ht : Injective test := by
    intro ν σ he
    apply Subtype.ext
    apply (rawChargeRadonEquiv B).symm.injective
    apply FinitePositiveEventCharge.ext_value
    intro E
    exact (ENNReal.toReal_eq_toReal_iff' ((radonRawCharge ν.1).finite E)
      ((radonRawCharge σ.1).finite E)).mp (congrFun he E)
  let F (x : WeakBoundary m h) : K :=
    ⟨rawChargeRadon x.law,(rawChargeRadon_map_iff m h x.law).mpr x.extreme.1⟩
  have hF : Continuous F := by
    apply (ct.isClosedEmbedding ht).isEmbedding.continuous_iff.mpr
    refine values_continuous.congr fun x => funext fun E => ?_
    exact (congrArg ENNReal.toReal (rawChargeRadon_hat x.law E)).symm
  exact continuous_subtype_val.comp hF

/-- The event topology used on the charge boundary is exactly testing the
entire continuous predual of the Stone space. -/
theorem weakStar_predual_iff {Z : Type*} [TopologicalSpace Z] (g : Z → WeakBoundary m h) :
    Continuous g ↔ ∀ f : C(RawStoneSpace B,ℝ),
      Continuous fun z => ∫ y, f y ∂(stoneLaw (g z).law) := by
  constructor
  · intro hg f
    exact (FiniteMeasure.continuous_integral_continuousMap f).comp
      (continuous_subtype_val.comp (continuous_stone_law.comp hg))
  · intro ht
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro E
    exact (ht (rawStoneHatIndicator B E)).congr fun z =>
      (rawStone_integral_hatIndicator (stoneLaw (g z).law) E).trans
        (congrArg ENNReal.toReal (rawChargeRadon_hat (g z).law E))
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
