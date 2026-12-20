module
public import SKTLawContact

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


def clockIndex (k : ℕ) (t : ℝ) := ⌊t*((k:ℝ)+1)⌋₊

theorem on_cell (k i : ℕ) (v : t ∈ Set.Ico (level k i) (level k (i+1))) : clockIndex k t = i := by
  have p : (0:ℝ) < k+1 := by positivity
  have a := (div_le_iff₀ p).mp v.1
  have b := (lt_div_iff₀ p).mp v.2
  unfold clockIndex
  exact Nat.floor_eq_iff (le_trans (by positivity) a) |>.mpr ⟨a,by push_cast at b; exact b⟩

theorem step_integral (k : ℕ) (w : ℕ → ℝ) :
    (∫ t, w (clockIndex k t) ∂clock) = ∑ i ∈ Finset.range (k+1), (1/((k:ℝ)+1))*w i := by
  let f := fun y => w (clockIndex k y)
  have a (i) : level k i ≤ level k (i+1) := level_mono k (Nat.le_succ _)
  have e (i) : f =ᵐ[volume.restrict (Set.Ioc (level k i) (level k (i+1)))] fun _ => w i := by
    rw [← Measure.restrict_congr_set Ico_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    exact congrArg w (on_cell k i ht)
  have m (i) : IntervalIntegrable f volume (level k i) (level k (i+1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (a i)]
    exact (integrableOn_const (measure_Ioc_lt_top (μ:=volume)).ne).congr (e i).symm
  have b := intervalIntegral.sum_integral_adjacent_intervals (a:=level k) (n:=k+1) (fun i _ => m i)
  rw [show level k 0 = 0 by simp [level], level_top, intervalIntegral.integral_of_le zero_le_one] at b
  unfold clock
  change (∫ y in Set.Ioc (0:ℝ) 1, f y) = _
  rw [← b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_of_le (a i),integral_congr_ae (e i),setIntegral_const,
    Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr (a i)),smul_eq_mul]
  unfold level;push_cast;ring

theorem cell_index_meas (k : ℕ) : Measurable (clockIndex k) := by
  unfold clockIndex
  apply Monotone.measurable
  exact fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_right h (by positivity))

-- REPORTS
end SK
end
end
#check SK.on_cell
#print axioms SK.on_cell
#check SK.step_integral
#print axioms SK.step_integral
#check SK.cell_index_meas
#print axioms SK.cell_index_meas
