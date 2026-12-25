import IU231IdealCore
import IU231CategoryZeroOne

/-! Least-Supports.tex 519–522, 581–583. A version changes neither
coordinate in the comparison, almost everywhere for each fixed mask.
Adapt the countable basis argument of IUPrimeExtensionCategoryTests
to Baire preimages of opens. -/
open Set Function Filter Topology TopologicalSpace MeasureTheory
open InvariantsUniversality.PrimeExtension
open scoped Classical Topology
namespace InvariantsUniversality.Resampling
noncomputable section

def BaireMap {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] (f : A → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → BaireMeasurableSet (f ⁻¹' V)

theorem BaireMap.version {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [BaireSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X → Y} (hf : BaireMap f) :
    ∃ g : X → Y, Measurable g ∧ f =ᶠ[residual X] g := by
  let B := countableBasis Y
  let : Countable B := (countable_countableBasis Y).to_subtype
  have ops (V : B) : ∃ U : Set X,IsOpen U ∧ (f ⁻¹' V.val) =ᵇ U :=
    (hf V.val ((isBasis_countableBasis Y).isOpen V.property)).residualEq_isOpen
  choose U ho he using ops
  let C : Set X := {x | ∀ V : B,f x∈V.val ↔ x∈U V}
  have hr : C∈residual X :=
    eventually_countable_forall.2 (fun V => (he V).mem_iff)
  have hc : ContinuousOn f C := by
    apply (isBasis_countableBasis Y).continuousOn_iff.mpr
    intro V hV
    let v : B := ⟨V,hV⟩
    refine ⟨U v,ho v,?_⟩
    ext x
    constructor
    · rintro ⟨h,hc⟩
      exact ⟨(hc v).mp h,hc⟩
    · rintro ⟨h,hc⟩
      exact ⟨(hc v).mpr h,hc⟩
  obtain ⟨D,sub,gd,dd⟩ := mem_residual.mp hr
  have m : Measurable (D.restrict f) :=
    (continuousOn_iff_continuous_restrict.mp (hc.mono sub)).measurable
  obtain ⟨g,mg,e⟩ := (MeasurableEmbedding.subtype_coe gd.measurableSet).exists_measurable_extend
    m (fun x => ⟨f x⟩)
  refine ⟨g,mg,?_⟩
  filter_upwards [residual_of_dense_Gδ gd dd] with x hx
  exact (congrFun e ⟨x,hx⟩).symm

variable {X : ℕ → Type*} {Y : Type*} {f g : Bank X → Y}
    {L : Filter (Pair X)} {l : Filter (Bank X)}

theorem event_version (first : Tendsto Prod.fst L l)
    (resamp : ∀ a, Tendsto (fun p : Pair X => splice a p.1 p.2) L l)
    (eq : f =ᶠ[l] g) (F : Y → Y → Prop) (a : Set ℕ) :
    event f F a =ᶠ[L] event g F a := by
  filter_upwards [first.eventually eq, (resamp a).eventually eq] with p h k
  change F (f p.1) (f (splice a p.1 p.2)) = F (g p.1) (g (splice a p.1 p.2))
  exact congrArg₂ F h k

theorem positive_version (first : Tendsto Prod.fst L l)
    (resamp : ∀ a, Tendsto (fun p : Pair X => splice a p.1 p.2) L l)
    (eq : f =ᶠ[l] g) (C : Set (Y × Y)) :
    {a | ∃ᶠ p in L, readPair f a p ∈ C} = {a | ∃ᶠ p in L, readPair g a p ∈ C} := by
  ext a
  have h := event_version first resamp eq (fun x y => (x,y) ∈ C) (bitsSupport a)
  exact not_congr (eventually_congr (h.mem_iff.mono fun _ hp => not_congr hp))

variable [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y]

theorem measurable_read (mf : Measurable f) (a : Cantor) : Measurable (readPair f a) :=
  (mf.comp measurable_fst).prodMk (mf.comp (measurable_splice (bitsSupport a)))

theorem measurable_event (mf : Measurable f) {F : Y → Y → Prop}
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2}) (a : Set ℕ) :
    MeasurableSet (event f F a) :=
  mF.preimage ((mf.comp measurable_fst).prodMk (mf.comp (measurable_splice a)))

theorem measure_tendsto {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {u : A → B} {m : Measure A} {n : Measure B} (p : MeasurePreserving u m n) :
    Tendsto u (ae m) (ae n) := p.quasiMeasurePreserving.tendsto_ae

theorem completed_event (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [StandardBorelSpace Y] (hf : NullMeasurable f (Measure.infinitePi μ))
    {F : Y → Y → Prop} (mF : MeasurableSet {p : Y × Y | F p.1 p.2}) (a : Set ℕ) :
    NullMeasurableSet (event f F a) (pairLaw μ) := by
  obtain ⟨g,mg,eq⟩ := hf.aemeasurable
  exact (measurable_event mg mF a).nullMeasurableSet.congr
    (event_version (measure_tendsto measurePreserving_fst)
      (fun b => measure_tendsto (preserving_splice μ b)) eq.symm F a)

variable [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)] [∀ i, BorelSpace (X i)]
    [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]

theorem baire_event (hf : BaireMap f)
    {F : Y → Y → Prop} (mF : MeasurableSet {p : Y × Y | F p.1 p.2}) (a : Set ℕ) :
    BaireMeasurableSet (event f F a) := by
  obtain ⟨g,mg,eq⟩ := hf.version
  exact (measurable_event mg mF a).baireMeasurableSet.congr
    (event_version (tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst)
      (fun b => tendsto_residual_of_isOpenMap (continuous_splice b) (isOpenMap_splice b))
      eq.symm F a)

end
#print axioms BaireMap.version
#print axioms event_version
#print axioms positive_version
#print axioms completed_event
#print axioms baire_event
end InvariantsUniversality.Resampling
