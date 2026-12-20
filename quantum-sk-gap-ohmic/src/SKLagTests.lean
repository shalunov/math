module
public import SKFrequency

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}

structure NormalLag (β : ℝ) (c : ℝ → ℝ) : Prop where
  cont : ContinuousOn c (Icc 0 β)
  start : c 0 = 1

def LagMatch (β : ℝ) (c : ℝ → ℝ) (ρ : CompactP) : Prop :=
  ∀ t ∈ Ioo 0 β, compactLag β ρ t = c t

theorem lag_fraction (hb : 0 < β) (ht : t ∈ Ioo 0 β) : t/β ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos ht.1 hb,(div_lt_one hb).mpr ht.2⟩

theorem lag_test_cont (hb : 0 < β) (ht : t ∈ Ioo 0 β) :
    Continuous (fun q : CompactP => compactLag β q t) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨testK (t/β),testK_cont (Ioo_subset_Icc_self (lag_fraction hb ht))⟩ : ContinuousMap CompactX ℝ)

theorem lag_time_cont (hb : 0 < β) (q : CompactP) :
    ContinuousOn (compactLag β q) (Ioo 0 β) := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  exact tendsto_nhds_iff_seq_tendsto.mpr fun _ h =>
    moving_kernel (lag_fraction hb hu) (h.div_const β) tendsto_const_nhds

theorem decode_test (hb : 0 < β) (h : atFinite ρ) (u : ℝ) :
    thermalLag β (decode β ρ) u = compactLag β ρ u := by
  rw [thermalLag,decode,ProbabilityMeasure.toMeasure_map,integral_map
    (fromX_meas β).aemeasurable (thermal_kernel_cont β u).aestronglyMeasurable]
  exact integral_congr_ae (h.mono fun x hx => fromX_test hb u x hx)

theorem compact_finite (β : ℝ) (ν : SpectrumP) : atFinite (compactify β ν) := by
  rw [atFinite,compactify,ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff (freqX_cont β).measurable.aemeasurable
    (measurableSet_lt measurable_const measurable_subtype_coe)).mpr
      (Eventually.of_forall fun _ => Real.exp_pos _)

theorem compact_test (hb : 0 < β) (h : NonnegFreq ν) (u : ℝ) :
    compactLag β (compactify β ν) u = thermalLag β ν u := by
  rw [← decode_test hb (compact_finite _ _),decode_compact hb h]

theorem testK_unit {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (x : CompactX) :
    testK v x ∈ Icc (0:ℝ) 1 := by
  have p := x.property.1
  have a := Real.rpow_le_one p x.property.2 hv.1
  have b := Real.rpow_le_one p x.property.2 (sub_nonneg.mpr hv.2)
  have d := Real.rpow_add_of_nonneg p hv.1 (sub_nonneg.mpr hv.2)
  rw [add_sub_cancel,Real.rpow_one] at d
  unfold testK ratioK
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)])⟩

theorem interior_mass (hb : 0 < β) (q : CompactP) (ht : t ∈ Ioo 0 β) :
    compactLag β q t ≤ (q : Measure CompactX).real {x | 0 < x.val} := by
  have a := lag_fraction hb ht
  have b := Ioo_subset_Icc_self a
  let s := {x : CompactX | 0 < x.val}
  have hs : MeasurableSet s := measurableSet_lt measurable_const measurable_subtype_coe
  have l (x : CompactX) : testK (t/β) x ≤ s.indicator (fun _ => (1:ℝ)) x := by
    by_cases p : x ∈ s
    · rw [indicator_of_mem p];exact (testK_unit b x).2
    have z := le_antisymm (not_lt.mp (show ¬0 < x.val from p)) x.property.1
    rw [indicator_of_notMem p]
    simp [testK,ratioK,z,Real.zero_rpow a.1.ne',Real.zero_rpow (sub_pos.mpr a.2).ne']
  simpa only [compactLag,integral_indicator_const (1:ℝ) hs,smul_eq_mul,mul_one] using!
    integral_mono (μ := (q : Measure CompactX))
      ((testK_cont b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((integrable_const _).indicator hs) l

-- REPORTS
end SK
end
end
#check SK.lag_fraction
#print axioms SK.lag_fraction
#check SK.lag_test_cont
#print axioms SK.lag_test_cont
#check SK.lag_time_cont
#print axioms SK.lag_time_cont
#check SK.decode_test
#print axioms SK.decode_test
#check SK.compact_finite
#print axioms SK.compact_finite
#check SK.compact_test
#print axioms SK.compact_test
#check SK.testK_unit
#print axioms SK.testK_unit
#check SK.interior_mass
#print axioms SK.interior_mass
