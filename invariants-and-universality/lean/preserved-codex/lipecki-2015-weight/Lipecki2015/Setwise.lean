import Lipecki2015.Change
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {μ ν : Measure X} {p : S → X} {b : X → ℝ≥0∞} {v : Measure S}

theorem weighted_mass (hp : Measurable p) (m : v.map p = μ) (hb : Measurable b) :
    v.withDensity (b ∘ p) univ = ∫⁻ x, b x ∂μ := by
  rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,
    map_withDensity_pullback _ hp hb,m,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

/-- The variation of the discarded positive part, uniformly over the original family. -/
theorem removed_mass {a : X → ℝ≥0∞} (hp : Measurable p) (m : v.map p = μ)
    (ha : Measurable a) (hb : Measurable b) (l : a ≤ b) (fin : (∫⁻ x, b x ∂μ) ≠ ∞) :
    let P := v.withDensity (b ∘ p)
    let Q := v.withDensity (a ∘ p)
    Q ≤ P ∧ (P - Q) univ = (∫⁻ x, b x ∂μ) - (∫⁻ x, a x ∂μ) := by
  have w : v.withDensity (a ∘ p) ≤ v.withDensity (b ∘ p) :=
    withDensity_mono (Eventually.of_forall fun x => l (p x))
  let : IsFiniteMeasure (v.withDensity (b ∘ p)) :=
    ⟨by rw [weighted_mass hp m hb]; exact fin.lt_top⟩
  let := isFiniteMeasure_of_le _ w
  refine ⟨w,?_⟩
  rw [Measure.sub_apply MeasurableSet.univ w,weighted_mass hp m ha,weighted_mass hp m hb]

theorem truncate (hp : Measurable p) (m : v.map p = μ)
    (hb : Measurable b) (fin : (∫⁻ x, b x ∂μ) ≠ ∞) (n : ℕ) :
    (v.withDensity (b ∘ p) - v.withDensity ((fun x => min (b x) (n : ℝ≥0∞)) ∘ p)) univ =
      ∫⁻ x, b x - n ∂μ := by
  have ha : Measurable (fun x => min (b x) (n : ℝ≥0∞)) := hb.min measurable_const
  rw [(removed_mass hp m ha hb (fun _ => min_le_left _ _) fin).2,
    ← lintegral_sub (f := b) ha
      (ne_top_of_le_ne_top fin (lintegral_mono fun _ => min_le_left _ _))
      (Eventually.of_forall fun _ => min_le_left _ _)]
  apply lintegral_congr
  intro x
  rcases le_total (b x) (n : ℝ≥0∞) with k | k
  · rw [min_eq_left k,tsub_self,tsub_eq_zero_of_le k]
  · rw [min_eq_right k]

variable [TopologicalSpace Y] {P Q : Y → Measure S}

def Setwise (P : Y → Measure S) := ∀ E, MeasurableSet E → Continuous fun i => (P i).real E

theorem weighted_setwise (hp : Measurable p) (m : ∀ i, (P i).map p = μ)
    (c : Setwise P) (hb : Measurable b) (fin : (∫⁻ x, b x ∂μ) ≠ ∞) :
    Setwise (fun i => (P i).withDensity (b ∘ p)) := by
  intro E he
  revert fin
  refine Measurable.ennreal_induction
    (motive := fun b => (∫⁻ x, b x ∂μ) ≠ ∞ → Continuous fun i => ((P i).withDensity (b ∘ p)).real E)
    ?_ ?_ ?_ hb
  · intro a D hd fin
    have eq (i : Y) : ((P i).withDensity (D.indicator (fun _ => a) ∘ p)).real E =
        a.toReal * (P i).real (E ∩ p ⁻¹' D) := by
      have id : (D.indicator (fun _ => a) ∘ p) = (p ⁻¹' D).indicator (fun _ => a) := by
        ext x
        by_cases h : p x ∈ D <;> simp [h]
      rw [id,withDensity_indicator (hp hd),withDensity_const,measureReal_def,Measure.smul_apply,
        smul_eq_mul,ENNReal.toReal_mul,Measure.restrict_apply he,measureReal_def]
    simp_rw [eq]
    exact continuous_const.mul (c _ (he.inter (hp hd)))
  · intro f g _ hf hg u v fin
    have ff := ne_top_of_le_ne_top fin (lintegral_mono (f := f) fun _ => le_add_right le_rfl)
    have gg := ne_top_of_le_ne_top fin (lintegral_mono (f := g) fun _ => le_add_left le_rfl)
    have eq (i : Y) : ((P i).withDensity ((f+g) ∘ p)).real E =
        ((P i).withDensity (f ∘ p)).real E + ((P i).withDensity (g ∘ p)).real E := by
      change ((P i).withDensity ((f ∘ p) + (g ∘ p))).real E = _
      simp only [withDensity_add_left (hf.comp hp),measureReal_def,Measure.add_apply]
      apply ENNReal.toReal_add
      · exact ne_top_of_le_ne_top (by rwa [weighted_mass hp (m i) hf]) (measure_mono (subset_univ _))
      · exact ne_top_of_le_ne_top (by rwa [weighted_mass hp (m i) hg]) (measure_mono (subset_univ _))
    simp_rw [eq]
    exact (u ff).add (v gg)
  · intro f hf mono ih fin
    let g := fun x => ⨆ n, f n x
    have mg : Measurable g := Measurable.iSup hf
    have l (n : ℕ) : f n ≤ g := fun x => le_iSup (fun j => f j x) n
    have lim : Tendsto (fun n => (∫⁻ x, f n x ∂μ).toReal) atTop (𝓝 (∫⁻ x, g x ∂μ).toReal) := by
      have lt : Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, g x ∂μ)) := by
        unfold g
        rw [lintegral_iSup hf mono]
        exact tendsto_atTop_iSup fun n k nk => lintegral_mono (mono nk)
      exact (ENNReal.tendsto_toReal fin).comp lt
    apply continuous_of_uniform_approx_of_continuous
    intro U hu
    obtain ⟨ε,hε,d⟩ := Metric.uniformity_basis_dist.mem_iff.mp hu
    obtain ⟨n,t⟩ := (lim.eventually (eventually_gt_nhds
      (sub_lt_self (∫⁻ x, g x ∂μ).toReal hε))).exists
    refine ⟨_,ih n (ne_top_of_le_ne_top fin (lintegral_mono (l n))),fun i => d ?_⟩
    let r := (P i).withDensity (g ∘ p)
    let s := (P i).withDensity (f n ∘ p)
    have w : s ≤ r := (removed_mass hp (m i) (hf n) mg (l n) fin).1
    let : IsFiniteMeasure r := ⟨(weighted_mass hp (m i) mg).trans_lt fin.lt_top⟩
    let := isFiniteMeasure_of_le _ w
    change dist (r.real E) (s.real E) < ε
    rw [Real.dist_eq,measureReal_def,measureReal_def,abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top r E) (w E))),
      ← ENNReal.toReal_sub_of_le (w E) (measure_ne_top _ _),
      ← Measure.sub_apply he w]
    apply (ENNReal.toReal_mono (measure_ne_top (r-s) _) (measure_mono (subset_univ E))).trans_lt
    rw [show (r-s) univ = _ from (removed_mass hp (m i) (hf n) mg (l n) fin).2,
       ENNReal.toReal_sub_of_le (lintegral_mono (l n)) fin]
    exact sub_lt_comm.mp t

theorem Change.setwise [IsFiniteMeasure ν] (h : Change μ ν b)
    (hp : Measurable p) (m : ∀ i, (P i).map p = μ)
    (e : ∀ i, Q i = (P i).withDensity (b ∘ p)) (c : Setwise P) : Setwise Q := by
  rw [funext e]
  exact weighted_setwise hp m c h.measurable h.int

theorem Change.setwise_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Change μ ν b)
    (hp : Measurable p) (m : ∀ i, (P i).map p = μ)
    (e : ∀ i, Q i = (P i).withDensity (b ∘ p)) : Setwise P ↔ Setwise Q := by
  refine ⟨h.setwise hp m e,h.symm.setwise hp ?_ ?_⟩
  · intro i
    rw [e]
    exact h.marginal hp (m i)
  · intro i
    rw [e,h.undo hp (m i)]

end Lipecki2015
