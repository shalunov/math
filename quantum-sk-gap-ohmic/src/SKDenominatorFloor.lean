module
public import SKRestrictedGain

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {V : History n → ℝ}

theorem restore_floor (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (X : Kern) (v : Tame V) :
    -(β^2/4) ≤ sameLog Γ β X V (fun _ => 0) (missingPart β) := by
  obtain ⟨j,s⟩ := condition_rows hg hb hn X v (tame_const 0) (restore_tame β)
  rw [s]
  refine le_trans (b:=∫ _ : Sample n, -(β^2/4) ∂disorder n) (by simp)
    (integral_mono (integrable_const _) j ?_)
  intro g
  have := marked_bath_prob hg hb X v g
  have := free_prob hg hb 1
  let μ := (markedBath Γ β X V g).prod (freeLoops 1 Γ β)
  let H := fun (_ : Unit) (_ : Duo n 1) => (0:ℝ)
  have u : wickValue μ (fun _ => 0) H = 0 := by
    simp [wickValue,gValue,gLog,expoZ,gScore,H]
  have b : cavityAmp n ^ 2 ≤ 1 := by
    rw [cavity_amp_sq,div_le_one (by positivity)];linarith
  have w := wick_budget (μ:=μ) (tame_const 0) (F:=H) (fun _ => tame_const _)
    (restore_tame β) (by positivity : 0 ≤ β^2/2) (by
      intro p q
      simp only [H,zero_mul,sum_const_zero,zero_add,missing_dot hn]
      exact (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) (cross_unit ..))).trans (mul_le_of_le_one_left (by positivity) b))
  rw [u] at w
  exact le_trans (by linarith : -(β^2/4) ≤ 0 - β^2/2/2) w

theorem fixed_bounds (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (X : Kern) (v : Tame V) :
    fixedGain Γ β X V ∈ Set.Icc (ringFree Γ β X - β^2/2) (ringFree Γ β X + β^2/4) := by
  refine ⟨sub_le_comm.mp (gain_floor hg hb hn X v),?_⟩
  have b : 0 ≤ ∫ g, liveLoss Γ β X V g ∂disorder n := by
    apply integral_nonneg
    intro g
    have := ring_prob hg hb X
    have := marked_bath_prob hg hb X v g
    exact neg_nonneg.mpr (wick_nonpos (row_tame β))
  rw [fixedGain,(conditional_loss hg hb hn X v).2]
  linarith [restore_floor hg hb hn X v]

theorem tensor_bounds (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (X : Kern) (γ : ℝ) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) :
    tensorGain n Γ β γ X a ∈ Set.Icc (ringFree Γ β X - β^2/2) (ringFree Γ β X + β^2/4) := by
  refine ⟨gain_average_floor hg hb hn γ X ha,?_⟩
  have s := tensor_gain_fubini hg hb hn γ ha X
  have b := integral_mono_ae s.1 (integrable_const (ringFree Γ β X + β^2/4)) (by
    filter_upwards [(common_average hn).1] with z r
    have v : Tame (commonTilt β γ a z) := ⟨common_meas β γ a z,seriesCap γ z,
      fun x => (common_price hn a ha z r β γ x).2⟩
    exact (fixed_bounds hg hb hn X v).2)
  rw [integral_const,probReal_univ,one_smul] at b
  exact b

-- REPORTS
end SK
end
end
#check SK.restore_floor
#print axioms SK.restore_floor
#check SK.fixed_bounds
#print axioms SK.fixed_bounds
#check SK.tensor_bounds
#print axioms SK.tensor_bounds
