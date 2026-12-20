module
public import SKFQuadraticVariation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def differenceRate (V : ℕ → ℕ → ℝ) (k i : ℕ) := ((k:ℝ)+1)*(V k (i+1)-V k i)
def stoppedRate (V : ℕ → ℕ → ℝ) (t : ℝ) (k : ℕ) (s : ℝ) :=
  if clockIndex k s < clockIndex k t then differenceRate V k (clockIndex k s) else 0

theorem stopped_sum (V : ℕ → ℕ → ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    (∫ s, stoppedRate V t k s ∂clock) = V k (clockIndex k t) - V k 0 := by
  let f := fun i => if i < clockIndex k t then differenceRate V k i else 0
  change (∫ s, f (clockIndex k s) ∂clock) = _
  rw [step_integral,← Finset.sum_range_sub]
  have b := Finset.range_mono (left_index k h).1
  rw [←Finset.sum_subset (f:=fun i => (1/((k:ℝ)+1))*f i) b
    (by intro x _ hx; simp [f,show ¬ x < clockIndex k t by simpa using hx])]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show f i = differenceRate V k i from if_pos (Finset.mem_range.mp hi),differenceRate]
  field_simp

theorem stopped_limit (V : ℕ → ℕ → ℝ) (G : ℝ → ℝ)
    (b : ∀ᶠ k in atTop, ∀ i < k+1, |differenceRate V k i| ≤ B)
    (l : ∀ s ∈ Set.Ico (0:ℝ) 1,
      Tendsto (fun k => differenceRate V k (clockIndex k s)) atTop (𝓝 (G s)))
    (h : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun k => V k (clockIndex k t) - V k 0) atTop (𝓝 (∫ x in (0:ℝ)..t, G x)) := by
  have a : ∀ᵐ x ∂clock, x ∈ Set.Ico (0:ℝ) 1 := by
    rw [clock,← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ico
  have z : (∫ x in (0:ℝ)..t, G x) = ∫ x, (Set.Ico (0:ℝ) t).indicator G x ∂clock := by
    rw [intervalIntegral.integral_of_le h.1,integral_indicator measurableSet_Ico,clock,
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc,← Measure.restrict_congr_set Ico_ae_eq_Ioc,
      Measure.restrict_restrict measurableSet_Ico,
      Set.inter_eq_self_of_subset_left (Set.Ico_subset_Ico_right h.2)]
  rw [z]
  simp_rw [← stopped_sum V h]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B) _ _ (integrable_const _)
  · filter_upwards [a] with s hs
    by_cases y : s < t
    · rw [Set.indicator_of_mem (show s ∈ Set.Ico (0:ℝ) t from ⟨hs.1,y⟩)]
      apply (l s hs).congr'
      have e := (tracks_floor (r:=fun _ => t) (fun _ => h) tendsto_const_nhds).2
      filter_upwards [e.eventually (lt_mem_nhds y)] with k hk
      have v : clockIndex k s < clockIndex k t := lt_of_not_ge fun u => hk.not_ge
        ((level_mono k u).trans (left_index k ⟨hs.1,hs.2.le⟩).2.1)
      exact (if_pos v).symm
    rw [Set.indicator_of_notMem (show s ∉ Set.Ico (0:ℝ) t from fun p => y p.2)]
    apply tendsto_const_nhds.congr'
    filter_upwards with k
    have v : clockIndex k t ≤ clockIndex k s :=
      Nat.floor_mono (mul_le_mul_of_nonneg_right (le_of_not_gt y) (by positivity))
    exact (if_neg (not_lt.mpr v)).symm
  · filter_upwards with k
    exact ((measurable_of_countable (fun i => if i < clockIndex k t then differenceRate V k i else 0)).comp
      (cell_index_meas k)).aestronglyMeasurable
  filter_upwards [b] with k hk
  filter_upwards [a] with s hs
  rw [Real.norm_eq_abs,stoppedRate]
  split
  · exact hk _ (inner_index k hs)
  rw [abs_zero]
  exact (abs_nonneg _).trans (hk 0 (by omega))

-- REPORTS
end SK
end
end
#check SK.stopped_sum
#print axioms SK.stopped_sum
#check SK.stopped_limit
#print axioms SK.stopped_limit
