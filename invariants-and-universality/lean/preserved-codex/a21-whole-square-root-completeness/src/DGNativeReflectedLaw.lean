import DGNativeBranchDescent
import DDStationary
import Mathlib.Topology.Metrizable.Basic
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Decoration
open Function Filter Topology MeasureTheory Set TopologicalSpace
open scoped ENNReal
noncomputable section

abbrev TapePair := Tape Letter × Tape Letter

def counterShift (x : TapePair) : TapePair := (step x.1,back x.2)

theorem back_continuous : Continuous (back : Tape Letter → Tape Letter) :=
  continuous_pi fun i => continuous_apply (i-1)

theorem counterShift_continuous : Continuous counterShift :=
  (step_continuous.comp continuous_fst).prodMk (back_continuous.comp continuous_snd)

def reflectedCenter (w v : List Letter) (i : Nat) : TapePair :=
  (shiftTo (cyclic w) i,shiftTo (cyclic v) ((w.length:ℤ)-1-i))

theorem counter_reflect (w v : List Letter) (i : Nat) :
    counterShift (reflectedCenter w v i) = reflectedCenter w v (i+1) := by
  unfold counterShift reflectedCenter
  apply Prod.ext
  · simp only [shift_step,Nat.cast_add,Nat.cast_one]
  · funext j
    change cyclic v ((w.length:ℤ)-1-(i:ℤ)+(j-1)) = cyclic v ((w.length:ℤ)-1-((i+1:Nat):ℤ)+j)
    congr 1
    push_cast
    ring

theorem reflected_close (w v : List Letter) (h : w.length=v.length) :
    reflectedCenter w v w.length = reflectedCenter w v 0 := by
  unfold reflectedCenter
  apply Prod.ext
  · simpa only [Nat.cast_zero] using shift_cycle w
  · funext j
    simp only [shiftTo,Nat.cast_zero,sub_zero,cyclic]
    have he : (w.length:ℤ)-1-w.length+j = (w.length-1+j)-v.length := by omega
    rw [he,Int.sub_emod_right]

variable [MeasurableSpace Letter] [BorelSpace Letter]

def reflectedLaw (w v : List Letter) (hw : 0 < w.length) : ProbabilityMeasure TapePair :=
  ⟨(w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length, Measure.dirac (reflectedCenter w v i),
    ⟨by
      rw [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]
      simpa using ENNReal.inv_mul_cancel (show (w.length:ℝ≥0∞) ≠ 0 by positivity)
        (ENNReal.natCast_ne_top w.length)⟩⟩

theorem reflected_stationary (w v : List Letter) (hw : 0 < w.length) (he : w.length = v.length) :
    (reflectedLaw w v hw).map counterShift = reflectedLaw w v hw := by
  let f (i : Nat) := Measure.dirac (reflectedCenter w v i)
  have h0 : f w.length=f 0 := by simp [f,reflected_close w v he]
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map counterShift ((w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length, f i) = _
  rw [Measure.map_smul _ counterShift_continuous.measurable.aemeasurable,
    Measure.map_finset_sum counterShift_continuous.measurable.aemeasurable]
  change _ = (w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length, f i
  congr 1
  have hs (i : Nat) : (f i).map counterShift = f (i+1) := by
    simp only [f, Measure.map_dirac,counter_reflect]
  simp_rw [hs]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [hk] at h0 ⊢
  rw [Finset.sum_range_succ, Finset.sum_range_succ' f,h0]

theorem reflected_fst (w v : List Letter) (hw : 0 < w.length) :
    (reflectedLaw w v hw).map Prod.fst = rowLaw w hw := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map Prod.fst ((w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length,
    Measure.dirac (reflectedCenter w v i)) = _
  rw [Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_finset_sum measurable_fst.aemeasurable]
  simp only [Measure.map_dirac,reflectedCenter]
  rfl

theorem reflected_snd (w v : List Letter) (hw : 0 < w.length) (hv : 0 < v.length)
    (he : w.length=v.length) : (reflectedLaw w v hw).map Prod.snd = rowLaw v hv := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  change Measure.map Prod.snd ((w.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range w.length,
    Measure.dirac (reflectedCenter w v i)) =
      (v.length:ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range v.length, Measure.dirac (shiftTo (cyclic v) i)
  rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_finset_sum measurable_snd.aemeasurable,he]
  simp only [Measure.map_dirac,reflectedCenter]
  congr 1
  rw [← Finset.sum_range_reflect (fun i : Nat => Measure.dirac (shiftTo (cyclic v) i)) v.length]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  have hm : ((v.length-1-i : Nat):ℤ) = (w.length:ℤ)-1-i := by omega
  rw [hm]
variable (T : Trees) (e : Tolerances)

def reflectedLevels (j k : ∀ n, Nested.Variable.Row T n) (n : Nat) : ProbabilityMeasure TapePair :=
  reflectedLaw (Nested.DualGauge.twisted T e n (j n)) (Nested.DualGauge.twisted T e n (k n))
    (by rw [Nested.DualGauge.size_twisted]; exact (Nested.DualGauge.angleAt T e n).pos)

theorem reflected_levels_fst (j k : ∀ n, Nested.Variable.Row T n) (n : Nat) :
    (reflectedLevels T e j k n).map Prod.fst = levels T e j n :=
  reflected_fst _ _ _

theorem reflected_levels_snd (j k : ∀ n, Nested.Variable.Row T n) (n : Nat) :
    (reflectedLevels T e j k n).map Prod.snd = levels T e k n := by
  apply reflected_snd
  rw [Nested.DualGauge.size_twisted,Nested.DualGauge.size_twisted]

theorem reflected_levels_invariant (j k : ∀ n, Nested.Variable.Row T n) (n : Nat) :
    (reflectedLevels T e j k n).map counterShift = reflectedLevels T e j k n := by
  apply reflected_stationary
  rw [Nested.DualGauge.size_twisted,Nested.DualGauge.size_twisted]

theorem reflected_subseq (j k : ∀ n, Nested.Variable.Row T n) :
    ∃ (η : ProbabilityMeasure TapePair) (φ : Nat → Nat),
      StrictMono φ ∧ Tendsto (reflectedLevels T e j k ∘ φ) atTop (𝓝 η) ∧
      MeasurePreserving counterShift (η : Measure TapePair) (η : Measure TapePair) ∧
      Tendsto (levels T e j ∘ φ) atTop (𝓝 (η.map Prod.fst)) ∧
      Tendsto (levels T e k ∘ φ) atTop (𝓝 (η.map Prod.snd)) ∧
      (∀ᵐ x ∂((η.map Prod.fst : ProbabilityMeasure (Tape Letter)) : Measure _), paths T e x) ∧
      (∀ᵐ x ∂((η.map Prod.snd : ProbabilityMeasure (Tape Letter)) : Measure _), paths T e x) := by
  let _ : HasOuterApproxClosed TapePair := by
    change HasOuterApproxClosed (Tape Letter × Tape Letter)
    infer_instance
  obtain ⟨η,_,φ,hφ,hη⟩ := isCompact_univ.tendsto_subseq
    (x:=reflectedLevels T e j k) (fun _ => mem_univ _)
  have hstat : Tendsto (reflectedLevels T e j k ∘ φ) atTop (𝓝 (η.map counterShift)) := by
    apply ((ProbabilityMeasure.continuous_map counterShift_continuous).continuousAt.tendsto.comp hη).congr'
    exact Eventually.of_forall fun n => reflected_levels_invariant T e j k (φ n)
  have hμ : MeasurePreserving counterShift (η : Measure TapePair) (η : Measure TapePair) :=
    ⟨counterShift_continuous.measurable,
      congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hstat hη)⟩
  have hf : Tendsto (levels T e j ∘ φ) atTop (𝓝 (η.map Prod.fst)) := by
    apply ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hη).congr'
    exact Eventually.of_forall fun n => reflected_levels_fst T e j k (φ n)
  have hs : Tendsto (levels T e k ∘ φ) atTop (𝓝 (η.map Prod.snd)) := by
    apply ((ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hη).congr'
    exact Eventually.of_forall fun n => reflected_levels_snd T e j k (φ n)
  exact ⟨η,φ,hφ,hη,hμ,hf,hs,level_paths T e hφ hf,level_paths T e hφ hs⟩
end
end ToralAbC.Nested.Descent.Shift.Paired
