import IU11121Atoms
import PrintedGraphAlternativesLiteral

/-! Realization as equality of families of actual joint laws. -/
open Set MeasureTheory ProbabilityTheory Function unitInterval Cardinal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.MeasureExtensions
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair
namespace IU11121.Colored
variable {X Y J : Type} [MeasurableSpace X] [MeasurableSpace Y]

def Principal (μ : Measure X) (Q : Kernel X Y) : Set (Measure (X × Y)) :=
  {ρ | ρ ≪ μ ⊗ₘ Q ∧ ρ.map Prod.fst = μ}

theorem trace_realizes [MeasurableSingletonClass X] (Q : Kernel X Y) [IsMarkovKernel Q] (f : X → Y)
    (trace : UniversalTrace Q f) (μ : Measure X) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : rawGraphFamily μ f = Principal μ Q := by
  ext ρ
  have fin (hρ : ρ.map Prod.fst = μ) : IsFiniteMeasure ρ := by
    have : IsFiniteMeasure (ρ.map Prod.fst) := hρ.symm ▸ (inferInstance : IsFiniteMeasure μ)
    exact Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
  constructor
  · rintro ⟨hb,hρ⟩
    have := fin hρ
    refine ⟨Measure.AbsolutelyContinuous.mk ?_,hρ⟩
    intro D mD hZ
    let B := active Q D ∪ (read f D \ active Q D)
    have mb : MeasurableSet B :=
      (active_measurable Q mD).union (trace D mD).1.measurableSet
    have hz : μ B = 0 :=
      measure_union_null ((active_iff Q μ mD).mp hZ) ((trace D mD).1.measure_zero μ)
    have rect : ρ (Prod.fst ⁻¹' B) = 0 := by
      rw [← Measure.map_apply measurable_fst mb, hρ]
      exact hz
    rw [← measure_sdiff_null rect]
    apply (rawGraphBand_iff_null_avoidance f ρ).mp hb _ (mD.diff (measurable_fst mb))
    apply Set.disjoint_left.mpr
    rintro _ ⟨hd,hn⟩ ⟨x,rfl⟩
    exact hn ((Classical.em (x ∈ active Q D)).elim Or.inl (fun h => Or.inr ⟨hd,h⟩))
  · rintro ⟨ha,hρ⟩
    have := fin hρ
    refine ⟨(rawGraphBand_iff_null_avoidance f ρ).mpr ?_,hρ⟩
    intro D mD miss
    have emp : read f D = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x h => Set.disjoint_left.mp miss h ⟨x,rfl⟩)
    have small := (trace D mD).2.mp (emp.symm ▸ (countable_empty : (∅ : Set X).Countable))
    exact ha ((active_iff Q μ mD).mpr (small.measure_zero μ))

variable [StandardBorelSpace Y] [Nonempty Y]

theorem extreme_constraint (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : Kernel X Y) [IsMarkovKernel Q] (f : X → Y) (eq : rawGraphFamily μ f = Principal μ Q)
    (θ : Measure (X × Y)) (hm : θ ∈ rawGraphFamily μ f)
    (he : AffineExtremeLift (rawGraphFamily μ f) θ) :
    θ (diffuse Q) = 0 ∧ (∀ᵐ x ∂μ, ∃ y, Q x {y} ≠ 0) := by
  obtain ⟨g,mg,rfl,_⟩ := (rawGraphFamily_extreme_is_borel_selector μ f θ hm).mp he
  rw [eq] at hm
  exact selector_constraint μ Q g mg hm.1

theorem dense_necessary (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : Kernel X Y) [IsMarkovKernel Q] (f : X → Y) (eq : rawGraphFamily μ f = Principal μ Q)
    (dense : RawGraphSetwiseDense μ f) : AtomicAE μ Q := by
  let C : GraphOriginalEvent (X × Y) := ⟨diffuse Q,diffuse_measurable Q⟩
  let Z := {v : GraphOriginalEvent (X × Y) → ℝ | v C = 0}
  have closed : IsClosed Z := isClosed_eq (continuous_apply C) continuous_const
  have sub : rawGraphOriginalSetwiseRead ''
      {ρ | ρ ∈ rawGraphFamily μ f ∧ AffineExtremeLift (rawGraphFamily μ f) ρ} ⊆ Z := by
    rintro _ ⟨θ,⟨hm,he⟩,rfl⟩
    exact congrArg ENNReal.toReal (extreme_constraint μ Q f eq θ hm he).1
  have hm : μ ⊗ₘ Q ∈ rawGraphFamily μ f := by
    rw [eq]
    exact ⟨Measure.AbsolutelyContinuous.rfl,Measure.fst_compProd μ Q⟩
  apply pure_of_no_diffuse μ Q
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  exact closure_minimal sub closed (dense _ hm)

theorem first_reduction (agr : positiveContinuousAgreementOnReal) (reg : SupRegular uniformReal) :
    printedEveryCountablyGeneratedExtensionHasExtreme ∧
    RawGraphEverySetwiseDense uniformReal ∧
    ∀ {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
      (Q : Kernel ℝ Z) [IsMarkovKernel Q] (f : ℝ → Z),
      rawGraphFamily uniformReal f = Principal uniformReal Q → AtomicAE uniformReal Q := by
  have gn : rawProductGraphNull uniformReal := fun A _ tr => horizontal uniformReal reg A tr
  have d : RawGraphEverySetwiseDense uniformReal := printed_graph_alternatives_full.2.2.1.mp (printed_graph_alternatives_full.1.mpr gn)
  refine ⟨printed_positive_continuous_agreement_iff_extreme_enlargement.mp agr,d,?_⟩
  intro Z _ _ _ Q _ f h
  exact dense_necessary uniformReal Q f h (d f)

#print axioms trace_realizes
#print axioms dense_necessary
#print axioms first_reduction
end IU11121.Colored
