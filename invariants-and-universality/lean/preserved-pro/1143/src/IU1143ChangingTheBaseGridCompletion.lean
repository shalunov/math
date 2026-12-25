module

public import IU1143ChangingTheBaseOriginalSameHostSignedProfileWeights
public import IU1143ChangingTheBaseOriginalGridSameUFullBorelIntegralContinuity
public import IU1143ChangingTheBaseOriginalFiniteACRegularity
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Algebra.Order.Module.Basic

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143


noncomputable section

/-! §11.4.3. Two versions of the very same original physical restriction
give the very same indicator class. Use before comparing eventLp terms. -/

section OriginalEventReadVersions

variable {W : Type*} [MeasurableSpace W]

theorem original_sameHost_restrict_versions_ae_mem_iff
    (m : Measure W) {s t : Set W} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : m.restrict s = m.restrict t) :
    ∀ᵐ x ∂m, x ∈ s ↔ x ∈ t := by
  have a : ∀ᵐ x ∂m.restrict s, x ∈ t := by
    rw [h]
    exact ae_restrict_mem ht
  have b : ∀ᵐ x ∂m.restrict t, x ∈ s := by
    rw [← h]
    exact ae_restrict_mem hs
  exact (((ae_restrict_iff' hs).mp a).and ((ae_restrict_iff' ht).mp b)).mono
    (fun _ hx => ⟨hx.1, hx.2⟩)

theorem original_sameHost_restrict_versions_marked_indicator_ae
    (m : Measure W) {s t : Set W} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h : m.restrict s = m.restrict t) (C : Set W) :
    ((s ∩ C).indicator (fun _ => (1 : ℝ))) =ᵐ[m]
      ((t ∩ C).indicator (fun _ => (1 : ℝ))) := by
  classical
  filter_upwards [original_sameHost_restrict_versions_ae_mem_iff m hs ht h] with x hx
  have hmem : x ∈ s ∩ C ↔ x ∈ t ∩ C :=
    ⟨fun ha => ⟨hx.mp ha.1, ha.2⟩, fun ha => ⟨hx.mpr ha.1, ha.2⟩⟩
  by_cases ha : x ∈ s ∩ C
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hmem.mp ha)]
  · have hb : x ∉ t ∩ C := fun hc => ha (hmem.mpr hc)
    rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem hb]

end OriginalEventReadVersions

#print axioms original_sameHost_restrict_versions_ae_mem_iff
#print axioms original_sameHost_restrict_versions_marked_indicator_ae


/-! Pinned Mathlib Lp/completion receiver for the actual §11.4.3 grid.
It constructs the unique U rather than taking an isometry as data.
The dense source range is the original compact clopen grid theorem. -/

section OriginalGridLpCompletion

variable {ι V W : Type*} [MeasurableSpace V] [MeasurableSpace W]

private theorem original_gridLp_combination_norm
    (μ : Measure V) (A : ι → Set V) (u : ι → Lp ℝ 1 μ)
    (hu : ∀ i, (⇑(u i)) =ᵐ[μ] (A i).indicator (fun _ => (1 : ℝ)))
    (c : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ u c‖ =
      (∫⁻ x, ‖∑ i : ↥c.support, (A i).indicator (fun _ => c i) x‖ₑ ∂μ).toReal := by
  let l : Lp ℝ 1 μ := Finsupp.linearCombination ℝ u c
  have hh : (⇑l) =ᵐ[μ]
      (fun x => ∑ i : ↥c.support, (A i).indicator (fun _ => c i) x) :=
    (Lp.coeFn_linearCombination c u).trans
      (coefficientReadout_ae_of_eventRepresentatives μ A (fun i => ⇑(u i)) hu c)
  change ‖l‖ = _
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable l)]
  exact congrArg ENNReal.toReal
    (lintegral_congr_ae (hh.mono (fun _ hx => congrArg (fun t : ℝ => ‖t‖ₑ) hx)))

/-- The same source and host masses on every genuine finite profile determine
a single signed real L¹ isometry. Null linear combinations are handled by
the norm identity, not by assuming independent grid cells. -/
theorem original_gridLp_uniqueIsometry_of_actual_profiles
    (μ : Measure V) (ν : Measure W)
    (A : ι → Set V) (B : ι → Set W)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (u : ι → Lp ℝ 1 μ) (v : ι → Lp ℝ 1 ν)
    (hu : ∀ i, (⇑(u i)) =ᵐ[μ] (A i).indicator (fun _ => (1 : ℝ)))
    (hv : ∀ i, (⇑(v i)) =ᵐ[ν] (B i).indicator (fun _ => (1 : ℝ)))
    (hProfile : ∀ J : Finset ι,
      μ.map (finiteClopenProfile (fun i : ↥J => A i)) =
        ν.map (finiteClopenProfile (fun i : ↥J => B i)))
    (hDense : DenseRange (Finsupp.linearCombination ℝ u)) :
    ∃! U : Lp ℝ 1 μ →ₗᵢ[ℝ] Lp ℝ 1 ν, ∀ i, U (u i) = v i := by
  classical
  let e := Finsupp.linearCombination ℝ u
  let f := Finsupp.linearCombination ℝ v
  have hNorm (c : ι →₀ ℝ) : ‖f c‖ = ‖e c‖ := by
    change ‖Finsupp.linearCombination ℝ v c‖ = ‖Finsupp.linearCombination ℝ u c‖
    rw [original_gridLp_combination_norm ν B v hv c, original_gridLp_combination_norm μ A u hu c]
    exact congrArg ENNReal.toReal (finiteGrid_lintegral_enorm_eq_of_profileLaw μ ν
      (fun i : ↥c.support => A i) (fun i : ↥c.support => B i)
      (fun i => hA i) (fun i => hB i) (hProfile c.support) (fun i => c i)).symm
  let U := f.extendOfIsometry (e := e) hDense hNorm
  refine ⟨U, ?_, ?_⟩
  · intro i
    have hh := f.extendOfIsometry_eq (e := e) hDense hNorm (Finsupp.single i (1 : ℝ))
    simpa only [U, e, f, Finsupp.linearCombination_single, one_smul] using hh
  · intro V hV
    have hComp : V.toLinearMap.comp e = f := by
      apply LinearMap.ext
      intro c
      change V.toLinearMap (Finsupp.linearCombination ℝ u c) = Finsupp.linearCombination ℝ v c
      rw [Finsupp.apply_linearCombination]
      have hFun : (V.toLinearMap ∘ u) = v := funext hV
      rw [hFun]
    exact (LinearMap.extendOfIsometry_unique (f := f) (e := e) hDense hNorm V hComp).symm

/-- Consequently the original L¹ indicator convention is insensitive to
the particular measurable separator representative on the same host law. -/
theorem original_gridLp_indicator_of_same_host_restriction
    (m : Measure W) [IsFiniteMeasure m] {s t : Set W}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : m.restrict s = m.restrict t)
    {C : Set W} (hC : MeasurableSet C) :
    indicatorConstLp (μ := m) 1 (hs.inter hC) (measure_ne_top m _) (1 : ℝ) =
      indicatorConstLp (μ := m) 1 (ht.inter hC) (measure_ne_top m _) (1 : ℝ) := by
  apply Lp.ext
  exact indicatorConstLp_coeFn.trans
    ((original_sameHost_restrict_versions_marked_indicator_ae m hs ht h C).trans
      indicatorConstLp_coeFn.symm)

end OriginalGridLpCompletion

#print axioms original_gridLp_uniqueIsometry_of_actual_profiles
#print axioms original_gridLp_indicator_of_same_host_restriction


/-! Once the original marked integral equality is established for the
same U, the full measure cut yields positivity and the lattice identities.
No positive-grid-density or independent lattice-map premise is needed. -/

section OriginalSameUOrder

variable {V W : Type*} [MeasurableSpace V] [MeasurableSpace W]
variable {μ : Measure V} {ν : Measure W}

private theorem original_realLp_integral_norm (f : Lp ℝ 1 μ) :
    (∫ x, ‖f x‖ ∂μ) = ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable f)]
  exact integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f)

private theorem original_realLp_integral_abs (f : Lp ℝ 1 μ) :
    (∫ x, (|f|) x ∂μ) = ‖f‖ := by
  calc
    (∫ x, (|f|) x ∂μ) = ∫ x, ‖f x‖ ∂μ :=
      integral_congr_ae ((Lp.coeFn_abs f).mono (fun _ h => h.trans (Real.norm_eq_abs _).symm))
    _ = ‖f‖ := original_realLp_integral_norm f

/-- The positive and lattice parts of the original marked map are forced by
the signed real L¹ isometry and the *same* full-measure integral equality. -/
theorem original_sameU_lattice_of_totalMarkedIntegral
    (U : Lp ℝ 1 μ →ₗᵢ[ℝ] Lp ℝ 1 ν)
    (hIntegral : ∀ x, (∫ w, U x w ∂ν) = ∫ z, x z ∂μ) :
    Monotone U ∧ (∀ x, U |x| = |U x|) ∧
      (∀ x y, U (x ⊓ y) = U x ⊓ U y) ∧
      (∀ x y, U (x ⊔ y) = U x ⊔ U y) := by
  have hPositive (x : Lp ℝ 1 μ) (hx : 0 ≤ x) : 0 ≤ U x := by
    have hxnorm : (∫ z, x z ∂μ) = ‖x‖ := by
      calc
        (∫ z, x z ∂μ) = ∫ z, ‖x z‖ ∂μ :=
          integral_congr_ae (((Lp.coeFn_nonneg x).mpr hx).mono
            (fun z hz => (abs_of_nonneg hz).symm.trans (Real.norm_eq_abs (x z)).symm))
        _ = ‖x‖ := original_realLp_integral_norm x
    have hEq : (∫ w, U x w ∂ν) = ∫ w, ‖U x w‖ ∂ν :=
      (hIntegral x).trans (hxnorm.trans ((U.norm_map x).symm.trans
        (original_realLp_integral_norm (U x)).symm))
    have hInt : Integrable (⇑(U x)) ν := memLp_one_iff_integrable.mp (Lp.memLp (U x))
    have hle : (⇑(U x)) ≤ᵐ[ν] (fun w => ‖U x w‖) :=
      Filter.Eventually.of_forall fun w => (le_abs_self (U x w)).trans (Real.norm_eq_abs _).symm.le
    have he : (⇑(U x)) =ᵐ[ν] (fun w => ‖U x w‖) :=
      (integral_eq_iff_of_ae_le hInt hInt.norm hle).mp hEq
    apply (Lp.coeFn_nonneg (U x)).mp
    filter_upwards [he] with w hw
    change 0 ≤ U x w
    rw [hw]
    exact norm_nonneg _
  have hMono : Monotone U := by
    intro x y h
    have hh := hPositive (y - x) (sub_nonneg.mpr h)
    rw [map_sub] at hh
    exact sub_nonneg.mp hh
  have hAbs (x : Lp ℝ 1 μ) : U |x| = |U x| := by
    have hh : -(U |x|) ≤ U x := by
      have hneg : U (-x) ≤ U |x| := hMono (neg_le_abs x)
      rw [map_neg] at hneg
      exact (neg_le_neg hneg).trans_eq (neg_neg _)
    have hle : |U x| ≤ U |x| := sup_le (hMono (le_abs_self x)) (neg_le.mp hh)
    have hEq : (∫ w, (|U x|) w ∂ν) = ∫ w, U |x| w ∂ν := by
      calc
        (∫ w, (|U x|) w ∂ν) = ‖U x‖ := original_realLp_integral_abs (U x)
        _ = ‖x‖ := U.norm_map x
        _ = ∫ z, (|x|) z ∂μ := (original_realLp_integral_abs x).symm
        _ = ∫ w, U |x| w ∂ν := (hIntegral |x|).symm
    have hInt₁ : Integrable (⇑(|U x|)) ν := memLp_one_iff_integrable.mp (Lp.memLp (|U x|))
    have hInt₂ : Integrable (⇑(U |x|)) ν := memLp_one_iff_integrable.mp (Lp.memLp (U |x|))
    exact (Lp.ext ((integral_eq_iff_of_ae_le hInt₁ hInt₂
      ((Lp.coeFn_le _ _).mpr hle)).mp hEq)).symm
  refine ⟨hMono, hAbs, ?_, ?_⟩
  · intro x y
    rw [inf_eq_half_smul_add_sub_abs_sub' ℝ x y,
      inf_eq_half_smul_add_sub_abs_sub' ℝ (U x) (U y)]
    simp only [map_smul, map_sub, map_add, hAbs]
  · intro x y
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ x y,
      sup_eq_half_smul_add_add_abs_sub' ℝ (U x) (U y)]
    simp only [map_smul, map_sub, map_add, hAbs]

end OriginalSameUOrder

#print axioms original_sameU_lattice_of_totalMarkedIntegral


end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
