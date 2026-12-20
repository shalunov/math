module
public import SKTRationalClock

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


def railClip (k : ℕ) (t : ℝ) := max 0 (min t (level k k))

theorem clip_inside (k : ℕ) (t : ℝ) : railClip k t ∈ Set.Ico (0:ℝ) 1 := by
  refine ⟨le_max_left ..,max_lt zero_lt_one (lt_of_le_of_lt (min_le_right ..) ?_)⟩
  rw [level,div_lt_iff₀ (by positivity)]
  linarith

theorem clip_fixed (v : t ∈ Set.Ico (0:ℝ) 1) : ∀ᶠ k in atTop, railClip k t = t := by
  have q := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (sub_pos.mpr v.2))
  filter_upwards [q] with k y
  have j : t ≤ level k k := by
    have e : level k k + 1 / ((k:ℝ)+1) = 1 := by
      rw [level,← add_div,div_self (by positivity)]
    linarith
  rw [railClip,min_eq_left j,max_eq_right v.1]

theorem clip_slope (k : ℕ) (t u : ℝ) : |railClip k t - railClip k u| ≤ |t-u| := by
  have m : 0 ≤ level k k := by unfold level;positivity
  unfold railClip
  rw [abs_le]
  have g := le_abs_self (t-u)
  have l := neg_le_abs (t-u)
  grind

def clockNoise (β : ℝ) (k : ℕ) :=
  4*Real.sqrt (9*cellBudget β / ((k:ℝ)+1)) + 1/((k:ℝ)+1) * (9*cellBudget β)

theorem clock_noise_limit (β : ℝ) : Tendsto (clockNoise β) atTop (𝓝 0) := by
  have y : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t := (((y.const_mul (9*cellBudget β)).sqrt).const_mul (4:ℝ)).add (y.mul_const (9*cellBudget β))
  unfold clockNoise
  simpa [div_eq_mul_inv] using t

-- REPORTS
end SK
end
end
#check SK.clip_inside
#print axioms SK.clip_inside
#check SK.clip_fixed
#print axioms SK.clip_fixed
#check SK.clip_slope
#print axioms SK.clip_slope
#check SK.clock_noise_limit
#print axioms SK.clock_noise_limit
