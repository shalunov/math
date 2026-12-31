/- Radon probability measures in their faithful normed dual realization. -/
import PrintedExtremeProducts
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.ConditionalProbability
open Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology CompactlySupported Classical
open InvariantsUniversality.MeasureGeometry.ExtremeProducts
noncomputable section
namespace InvariantsUniversality.MeasureGeometry.Lipecki
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- The ambient Banach space uses the operator norm on the full dual of
continuous real functions. The weak topology below will use its full dual too. -/
abbrev Ambient (Y : Type*) [TopologicalSpace Y] := C(Y, ℝ) →L[ℝ] ℝ

omit [T2Space X] in
theorem integrable_cont (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    Integrable f μ :=
  f.continuous.integrable_of_hasCompactSupport (isClosed_closure.isCompact)

/-- The usual realization by integration. -/
def represent (μ : Measure X) [IsFiniteMeasure μ] : Ambient X :=
  LinearMap.mkContinuous
    ({ toFun := fun f : C(X, ℝ) => ∫ x, f x ∂μ
       map_add' := fun f g => integral_add (integrable_cont μ f) (integrable_cont μ g)
       map_smul' := fun a f => integral_smul a f } : C(X, ℝ) →ₗ[ℝ] ℝ)
    (μ.real univ) (fun f => by
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall f.norm_coe_le_norm))

omit [T2Space X] in
theorem represent_apply (μ : Measure X) [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    represent μ f = ∫ x, f x ∂μ := rfl

theorem faithful {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.Regular] [ν.Regular] (h : represent μ = represent ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact DFunLike.congr_fun h f.toContinuousMap

omit [T2Space X] in
theorem represent_add (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    represent (μ + ν) = represent μ + represent ν := by
  ext f
  exact integral_add_measure (integrable_cont μ f) (integrable_cont ν f)

local instance scaled_finite (μ : Measure X) [IsFiniteMeasure μ] (a : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal a • μ) := μ.smul_finite ENNReal.ofReal_ne_top

omit [T2Space X] in
theorem represent_smul (μ : Measure X) [IsFiniteMeasure μ] (a : ℝ) (ha : 0 ≤ a) :
    represent (ENNReal.ofReal a • μ) = a • represent μ := by
  ext f
  change (∫ x, f x ∂(ENNReal.ofReal a • μ)) = a • (∫ x, f x ∂μ)
  rw [integral_smul_measure, ENNReal.toReal_ofReal ha]

/-- Exactly the regular Borel probabilities, with their ordinary linear structure. -/
def radon (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] :
    Set (Ambient Y) :=
  {L | ∃ μ : Measure Y, ∃ _ : IsProbabilityMeasure μ, μ.Regular ∧ represent μ = L}

omit [CompactSpace X] in
theorem regular_mix (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.Regular] [ν.Regular] (a b : ℝ) :
    (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν).Regular := by
  have : (ENNReal.ofReal a • μ).Regular := Measure.Regular.smul ENNReal.ofReal_ne_top
  have : (ENNReal.ofReal b • ν).Regular := Measure.Regular.smul ENNReal.ofReal_ne_top
  infer_instance

theorem radon_convex : Convex ℝ (radon X) := by
  rintro _ ⟨μ,hμ,rμ,rfl⟩ _ ⟨ν,hν,rν,rfl⟩ a b ha hb hab
  have : IsProbabilityMeasure (ENNReal.ofReal a • μ + ENNReal.ofReal b • ν) := by
    constructor
    simp [← ENNReal.ofReal_add ha hb, hab]
  exact ⟨_,this,regular_mix μ ν a b, by
    rw [represent_add, represent_smul μ a ha, represent_smul ν b hb]⟩

omit [CompactSpace X] in
theorem regular_dirac (x : X) : (Measure.dirac x).Regular := by
  have : (Measure.dirac x).InnerRegular := by
    constructor
    intro s _ r h
    by_cases hx : x ∈ s
    · exact ⟨{x}, singleton_subset_iff.mpr hx, isCompact_singleton, by
        simpa [Measure.dirac_apply, hx] using h⟩
    · simp [Measure.dirac_apply, hx] at h
  infer_instance

def point (x : X) : Ambient X := represent (Measure.dirac x)

theorem point_mem (x : X) : point x ∈ radon X :=
  ⟨Measure.dirac x,inferInstance,regular_dirac x,rfl⟩

theorem point_inj : Injective (point (X := X)) := by
  intro x y he
  have := regular_dirac x
  have := regular_dirac y
  have h := DFunLike.congr_fun (faithful (μ := Measure.dirac x) (ν := Measure.dirac y) he) {y}
  by_contra hxy
  simp [hxy] at h

theorem represented_point {μ : Measure X} [IsProbabilityMeasure μ] {x : X}
    (h : μ {x} = 1) : represent μ = point x := by
  have hx : ∀ᵐ y ∂μ, y = x := (mem_ae_iff_prob_eq_one (measurableSet_singleton x)).2 h
  ext f
  change (∫ y, f y ∂μ) = (∫ y, f y ∂Measure.dirac x)
  rw [integral_congr_ae (hx.mono fun _ hy => congrArg f hy), integral_dirac]
  simp

theorem point_extreme (x : X) : point x ∈ (radon X).extremePoints ℝ := by
  refine mem_extremePoints_iff_left.mpr ⟨point_mem x,?_⟩
  rintro _ ⟨μ,hμ,rμ,rfl⟩ _ ⟨ν,hν,rν,rfl⟩ ⟨a,b,ha,hb,_,he⟩
  have := regular_dirac x
  have := regular_mix μ ν a b
  have hm : ENNReal.ofReal a • μ + ENNReal.ofReal b • ν = Measure.dirac x := by
    apply faithful
    rw [represent_add, represent_smul μ a ha.le, represent_smul ν b hb.le]
    exact he
  have h := DFunLike.congr_fun hm ({x}ᶜ : Set X)
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply,
    indicator_of_notMem (show x ∉ ({x}ᶜ : Set X) by simp), add_eq_zero, mul_eq_zero] at h
  exact represented_point ((prob_compl_eq_zero_iff (measurableSet_singleton x)).1
    (h.1.resolve_left (ENNReal.ofReal_pos.mpr ha).ne'))

end InvariantsUniversality.MeasureGeometry.Lipecki
