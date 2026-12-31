import Lipecki2015.Setwise
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {μ ν : Measure X} {p : S → X} {b : X → ℝ≥0∞} {v w : Measure S}

variable [TopologicalSpace Y] {P : Y → Measure S} [∀ i, IsFiniteMeasure (P i)]

private theorem grid (c : Setwise P) {E : Set S} (he : MeasurableSet E)
    (δ : ℝ≥0∞) (d : δ ≠ ∞) (n : ℕ) {f : S → ℝ≥0∞} (hf : Measurable f)
    (k : ∀ x, f x ≤ (n+1 : ℕ) * δ) :
    ∃ g : Y → ℝ, Continuous g ∧
    ∀ i, |((P i).withDensity f).real E - g i| ≤ δ.toReal * (P i).real E := by
  induction n generalizing f with
  | zero =>
    refine ⟨fun _ => 0,continuous_const,fun i => ?_⟩
    have u : (P i).withDensity f ≤ δ • P i := by
      rw [← withDensity_const]
      exact withDensity_mono (Eventually.of_forall fun x => by simpa using k x)
    rw [sub_zero,abs_of_nonneg measureReal_nonneg,measureReal_def,measureReal_def,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) (u E)
  | succ n ih =>
    let D := {x | δ ≤ f x}
    have hd : MeasurableSet D := measurableSet_le measurable_const hf
    let r := fun x => f x - D.indicator (fun _ => δ) x
    have mr : Measurable r := hf.sub (measurable_const.indicator hd)
    have l : ∀ x, r x ≤ (n+1 : ℕ) * δ := by
      intro x
      unfold r
      by_cases h : δ ≤ f x
      · rw [indicator_of_mem (show x ∈ D from h)]
        exact tsub_le_iff_right.mpr (by simpa only [Nat.cast_succ,add_mul,one_mul] using k x)
      · rw [indicator_of_notMem (show x ∉ D from h),tsub_zero,Nat.cast_succ,add_mul,one_mul]
        exact le_add_left (lt_of_not_ge h).le
    obtain ⟨g,cg,t⟩ := ih mr l
    have a : f = r + D.indicator (fun _ => δ) := by
      ext x
      symm
      apply tsub_add_cancel_of_le
      by_cases h : δ ≤ f x
      · rwa [indicator_of_mem (show x ∈ D from h)]
      · rw [indicator_of_notMem (show x ∉ D from h)]
        exact bot_le
    refine ⟨fun i => g i + δ.toReal * (P i).real (E ∩ D),
      cg.add (continuous_const.mul (c _ (he.inter hd))),fun i => ?_⟩
    have u : (P i).withDensity r ≤ (((n+1 : ℕ) : ℝ≥0∞) * δ) • P i := by
      rw [← withDensity_const]
      exact withDensity_mono (Eventually.of_forall l)
    have q : (P i).withDensity r E ≠ ∞ := ne_top_of_le_ne_top
      (by rw [Measure.smul_apply,smul_eq_mul]; finiteness) (u E)
    rw [a,withDensity_add_left mr,withDensity_indicator hd,withDensity_const,
      measureReal_add_apply q (by rw [Measure.smul_apply,smul_eq_mul]; finiteness)]
    have eq : (δ • (P i).restrict D).real E = δ.toReal * (P i).real (E ∩ D) := by
      rw [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
        Measure.restrict_apply he,measureReal_def]
    rw [eq,add_sub_add_right_eq_sub]
    exact t i

/-- No common marginal is required for a bounded multiplier. -/
theorem bounded_setwise (c : Setwise P) {M : ℝ} (m : 0 ≤ M) (u : ∀ i, (P i).real univ ≤ M)
    {f : S → ℝ≥0∞} (hf : Measurable f) {K : ℝ≥0∞} (fin : K ≠ ∞) (k : ∀ x, f x ≤ K) :
    Setwise fun i => (P i).withDensity f := by
  intro E he
  apply continuous_of_uniform_approx_of_continuous
  intro U hu
  obtain ⟨ε,hε,d⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
  let δ := ε / (M + 1)
  have pos : 0 < M + 1 := by positivity
  have hδ : 0 < δ := div_pos hε pos
  obtain ⟨n,hn⟩ := exists_nat_gt (K.toReal / δ)
  have bound : ∀ x, f x ≤ (n+1 : ℕ) * ENNReal.ofReal δ := by
    intro x
    apply (k x).trans
    apply (ENNReal.toReal_le_toReal fin (by finiteness)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hδ.le]
    exact ((div_lt_iff₀ hδ).mp hn).le.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hδ.le)
  obtain ⟨g,hg,err⟩ := grid c he _ ENNReal.ofReal_ne_top n hf bound
  refine ⟨g,hg,fun i => d ?_⟩
  change dist (((P i).withDensity f).real E) (g i) < ε
  rw [Real.dist_eq]
  apply (err i).trans_lt
  rw [ENNReal.toReal_ofReal hδ.le]
  calc
    _ < δ * (M+1) := mul_lt_mul_of_pos_left
      (((measureReal_mono (μ := P i) (subset_univ E)).trans (u i)).trans_lt
        (lt_add_one _)) hδ
    _ = ε := div_mul_cancel₀ _ pos.ne'
end Lipecki2015
