import IUHaydonIntegral
import Mathlib.Tactic.Linarith

/-! The positive extension represents a Radon law on the coherent threads.
The measurable space used here is explicitly Borel at a limit of any cofinality. -/

open Set MeasureTheory
open scoped CompactlySupported
namespace Haydon
noncomputable section

section Representation
variable {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem positive_extension (Φ : C(X, ℝ) →L[ℝ] ℝ)
    (hn : ‖Φ‖ ≤ 1) (hu : ∀ c : ℝ, Φ (ContinuousMap.const X c) = c)
    {f : C(X, ℝ)} (hf : 0 ≤ f) : 0 ≤ Φ f := by
  let g := ContinuousMap.const X ‖f‖ - f
  have hg : ‖g‖ ≤ ‖f‖ := by
    apply (g.norm_le (norm_nonneg _)).mpr
    intro x
    change ‖‖f‖ - f x‖ ≤ ‖f‖
    rw [Real.norm_eq_abs, abs_of_nonneg
      (sub_nonneg.mpr ((le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
        (f.norm_coe_le_norm x))))]
    exact sub_le_self _ (hf x)
  have h : Φ g ≤ ‖f‖ := calc
    Φ g ≤ ‖Φ g‖ := le_abs_self _
    _ ≤ ‖Φ‖ * ‖g‖ := Φ.le_opNorm g
    _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ ≤ ‖f‖ := by simpa using hg
  unfold g at h
  rw [map_sub, hu] at h
  linarith

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem radon_representation (Φ : C(X, ℝ) →L[ℝ] ℝ)
    (hn : ‖Φ‖ ≤ 1) (hu : ∀ c : ℝ, Φ (ContinuousMap.const X c) = c) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ ν.Regular ∧
      ∀ f : C(X, ℝ), ∫ x, f x ∂ν = Φ f := by
  let L : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun f := Φ f.toContinuousMap
      map_add' f g := map_add Φ f.toContinuousMap g.toContinuousMap
      map_smul' c f := map_smul Φ c f.toContinuousMap
      monotone' f g hfg := by
        have h := positive_extension Φ hn hu
          (f := g.toContinuousMap - f.toContinuousMap) (sub_nonneg.mpr hfg)
        rw [map_sub] at h
        exact sub_nonneg.mp h }
  let ν := RealRMK.rieszMeasure L
  have hν (f : C(X, ℝ)) : ∫ x, f x ∂ν = Φ f :=
    RealRMK.integral_rieszMeasure L ⟨f, HasCompactSupport.of_compactSpace _⟩
  refine ⟨ν, isProbabilityMeasure_iff_real.mpr ?_, by infer_instance, hν⟩
  simpa using (hν (ContinuousMap.const X 1)).trans (hu 1)

omit [T2Space X] in
theorem integral_continuous (ν : Measure X) [IsProbabilityMeasure ν] :
    Continuous fun f : C(X, ℝ) => ∫ x, f x ∂ν := by
  let L : C(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun f := ∫ x, f x ∂ν
      map_add' f g := integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' c f := integral_smul c f }
  have h (f : C(X, ℝ)) : ‖L f‖ ≤ 1 * ‖f‖ := by
    change ‖∫ x, f x ∂ν‖ ≤ _
    simpa using (norm_integral_le_of_norm_le_const (μ := ν) (f := f)
      (ae_of_all _ f.norm_coe_le_norm))
  exact (L.mkContinuous 1 h).continuous

end Representation

variable {ι : Type} [LinearOrder ι] [Nonempty ι] {K : ι → Type}
    [∀ i, TopologicalSpace (K i)] [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)]
    (p : ∀ i j : ι, i ≤ j → C(K j, K i))
    [∀ i, MeasurableSpace (K i)] [∀ i, BorelSpace (K i)]
    (μ : ∀ i, Measure (K i)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, (μ i).Regular]

local instance limitMeasurable : MeasurableSpace (Limit p) := borel _
local instance limitBorel : BorelSpace (Limit p) := ⟨rfl⟩

theorem law_unique (ν ρ : Measure (Limit p)) [IsProbabilityMeasure ν] [ν.Regular]
    [IsProbabilityMeasure ρ] [ρ.Regular]
    (he : ∀ i, ν.map (proj p i) = ρ.map (proj p i)) : ν = ρ := by
  have h : EqOn (fun f : C(Limit p, ℝ) => ∫ x, f x ∂ν)
      (fun f : C(Limit p, ℝ) => ∫ x, f x ∂ρ) (↑(cylinders p)) := by
    rintro f ⟨i,g,hg⟩
    have h1 := congrArg (fun η => ∫ x, g x ∂η) (he i)
    rw [integral_map (proj p i).continuous.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map (proj p i).continuous.aemeasurable g.continuous.aestronglyMeasurable] at h1
    exact (integral_congr_ae (ae_of_all ν hg)).trans
      (h1.trans (integral_congr_ae (ae_of_all ρ hg)).symm)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact h.closure (integral_continuous ν) (integral_continuous ρ)
    ((cylinders_dense p) f.toContinuousMap)

/-- At every nonempty limit, including the first uncountable one, the
compatible stage laws determine a unique Radon probability on the actual
inverse limit. The equalities of measures apply to every Borel set. -/
theorem limit_law [∀ i, Nonempty (K i)] (hid : ∀ i x, p i i le_rfl x = x)
    (hcomp : ∀ i j k (h : i ≤ j) (g : j ≤ k) x, p i j h (p j k g x) = p i k (h.trans g) x)
    (hs : ∀ i j h, Function.Surjective (p i j h))
    (hμ : ∀ i j h, (μ j).map (p i j h) = μ i) :
    ∃! ν : Measure (Limit p), IsProbabilityMeasure ν ∧ ν.Regular ∧
      ∀ i, ν.map (proj p i) = μ i := by
  obtain ⟨Φ, hn, he⟩ := extend_integral p μ (proj_surjective p hid hcomp hs) hμ
  have hu (c : ℝ) : Φ (ContinuousMap.const _ c) = c := by
    let i := Classical.arbitrary ι
    have h := he i (ContinuousMap.const _ c)
    exact h.trans (by simp)
  obtain ⟨ν, hν, hr, hv⟩ := radon_representation Φ hn hu
  have hm (i : ι) : ν.map (proj p i) = μ i := by
    have : (ν.map (proj p i)).InnerRegular :=
      Measure.InnerRegular.map_of_continuous (proj p i).continuous
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    change (∫ x, g.toContinuousMap x ∂ν.map (proj p i)) = ∫ x, g.toContinuousMap x ∂μ i
    rw [integral_map (proj p i).continuous.aemeasurable g.continuous.aestronglyMeasurable]
    exact (hv (g.toContinuousMap.comp (proj p i))).trans (he i g.toContinuousMap)
  refine ⟨ν, ⟨hν, hr, hm⟩, ?_⟩
  rintro ρ ⟨hρ, hrρ, heρ⟩
  exact law_unique p ρ ν fun i => (heρ i).trans (hm i).symm

#print axioms positive_extension
#print axioms radon_representation
#print axioms law_unique
#print axioms limit_law
end
end Haydon
