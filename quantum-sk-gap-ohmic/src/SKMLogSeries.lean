module
public import SKMDrawMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}

def markMass (c : Pattern m l) (r : ℕ → ℝ) (F : ℝ → P → ℝ) (z : Batch P m l) :=
  ∫ i, Real.exp (Function.uncurry F (observation c r i z)) ∂flat m

def batchLog (c : Pattern m l) (r : ℕ → ℝ) (μ : Measure P) (F : ℝ → P → ℝ) :=
  ∫ z, Real.log (markMass c r F z) ∂batchLaw μ m l

def markedGrid (ρ : ProbabilityMeasure ReplicaTape) (k l : ℕ) (r : ℕ → ℝ)
    (μ : Measure P) (F : ℝ → P → ℝ) (m : ℕ) :=
  mixKeys ρ k (fun c : Pattern m l => batchLog c r μ F)

omit [MeasurableSpace P] in
theorem loss_mass [NeZero m] (c : Pattern m l) (r : ℕ → ℝ) (F : ℝ → P → ℝ) (z : Batch P m l) :
    1 - avgLoss c r F z = markMass c r F z := by
  unfold avgLoss markMass markLoss lossY
  simp only [neg_neg]
  rw [integral_sub (integrable_const _) (tame_int (finite_tame _))]
  simp

theorem loss_ratio [NeZero m] (h : boundedBranch L F) (c : Pattern m l)
    (r : ℕ → ℝ) (z : Batch P m l) (n : ℕ) :
    |avgLoss c r F z ^ (n+1) / ((n:ℝ)+1)| ≤ lossY L ^ (n+1) := by
  rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1),abs_pow]
  exact (div_le_self (by positivity) (by simp)).trans
    (pow_le_pow_left₀ (abs_nonneg _) (avg_loss_range h c r z) _)

theorem log_batch_sum [NeZero m] (h : boundedBranch L F) (c : Pattern m l)
    (r : ℕ → ℝ) (μ : Measure P) [IsProbabilityMeasure μ] :
    HasSum (fun n : ℕ => (∫ z, avgLoss c r F z ^ (n+1) ∂batchLaw μ m l) / ((n:ℝ)+1))
      (-batchLog c r μ F) := by
  let G := fun (n : ℕ) (z : Batch P m l) => avgLoss c r F z ^ (n+1) / ((n:ℝ)+1)
  have hq : 0 ≤ lossY L := by
    obtain ⟨p,_⟩ := (Eventually.of_forall (fun _ : P => trivial) : ∀ᵐ _ ∂μ, True).exists
    exact (loss_range (h.2 0 p)).1.trans (loss_range (h.2 0 p)).2
  have hmeas : Measurable (avgLoss c r F) := by
    unfold avgLoss
    simp_rw [flat_integral]
    exact (Finset.measurable_fun_sum _ fun i _ => (markLoss_tame h c r i).1).div_const _
  have g (n) : Integrable (G n) (batchLaw μ m l) :=
    tame_int ⟨by unfold G;fun_prop,_,fun z => loss_ratio h c r z n⟩
  have v : Summable (fun n => ∫ z, ‖G n z‖ ∂batchLaw μ m l) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
      ((summable_geometric_of_lt_one hq (loss_lt _)).comp_injective (add_left_injective 1))
    intro n
    refine (integral_mono (g n).norm (integrable_const (lossY L^(n+1))) ?_).trans_eq (by simp)
    exact fun z => (Real.norm_eq_abs _).trans_le (loss_ratio h c r z n)
  have b (z : Batch P m l) : (∑' n, G n z) = -Real.log (markMass c r F z) := by
    have w := Real.hasSum_pow_div_log_of_abs_lt_one ((avg_loss_range h c r z).trans_lt (loss_lt L))
    rw [loss_mass] at w
    exact w.tsum_eq
  have w := hasSum_integral_of_summable_integral_norm g v
  simp_rw [b,integral_neg] at w
  simp only [G,integral_div] at w
  exact w

theorem marked_sum [NeZero m] (h : boundedBranch L F)
    (ρ : ProbabilityMeasure ReplicaTape) (k l : ℕ) (r : ℕ → ℝ) (μ : Measure P) [IsProbabilityMeasure μ] :
    HasSum (fun n : ℕ => drawMoment ρ k l r μ F m (n+1) / ((n:ℝ)+1))
      (-markedGrid ρ k l r μ F m) := by
  have w := hasSum_sum (s:=Finset.univ)
    (fun (c : Pattern m l) _ => (log_batch_sum h c r μ).mul_left
      (ρ.toMeasure.real {x | keys k l m x = c}))
  simp only [drawMoment,markedGrid,mix_expand,Finset.sum_div,mul_div_assoc,mul_neg,Finset.sum_neg_distrib] at w ⊢
  exact w

-- REPORTS
end SK
end
end
#check SK.loss_mass
#print axioms SK.loss_mass
#check SK.loss_ratio
#print axioms SK.loss_ratio
#check SK.log_batch_sum
#print axioms SK.log_batch_sum
#check SK.marked_sum
#print axioms SK.marked_sum
