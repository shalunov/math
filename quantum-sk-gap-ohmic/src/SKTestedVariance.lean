module
public import SKInverseRow

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

def testedCov (μ : Measure P) (F : ι → P → ℝ) :=
  expoZ (μ.prod μ) (Function.uncurry (rowDot F)) - 1

theorem row_variance (k : ∀ i, Tame (F i)) :
    Integrable (fun g => (rowMass μ F g-1)^2) (white ι) ∧
    (∫ g, (rowMass μ F g-1)^2 ∂white ι) = testedCov μ F := by
  obtain ⟨u,v⟩ := row_mass_mean (μ:=μ) k
  obtain ⟨w,z⟩ := row_mass_second (μ:=μ) k
  have e (g) : (rowMass μ F g-1)^2 = rowMass μ F g ^ 2 - 2*rowMass μ F g + 1 := by ring
  simp_rw [e]
  refine ⟨(w.sub (u.const_mul _)).add (integrable_const _),?_⟩
  have h : Integrable (fun g => rowMass μ F g ^ 2 - 2*rowMass μ F g) (white ι) :=
    w.sub (u.const_mul 2)
  rw [integral_add h (integrable_const _),integral_sub w (u.const_mul _),integral_const_mul,
    v,z,integral_const,probReal_univ,one_smul,testedCov]
  ring

theorem row_log_int (k : ∀ i, Tame (F i)) :
    Integrable (fun g => Real.log (rowMass μ F g)) (white ι) :=
  g_log_int (tame_const _) k _ _

theorem wick_nonpos (k : ∀ i, Tame (F i)) : wickValue μ (fun _ => 0) F ≤ 0 := by
  have h := row_mass_mean (μ:=μ) k
  have q : (fun g => Real.exp (Real.log (rowMass μ F g))) = rowMass μ F :=
    funext fun g => Real.exp_log (expo_pos (noise_tame k g))
  have w := exp_center_le (row_log_int (μ:=μ) k) (by rw [q];exact h.1)
  rw [q,h.2,Real.exp_le_one_iff] at w
  exact w

theorem tested_loss (k : ∀ i, Tame (F i)) (r : ∀ p, rowDot F p p ≤ C)
    {t : ℝ} (ht : 0 < t) :
    2*t*(-wickValue μ (fun _ => 0) F) ≤ t^2*Real.exp (3*C) + testedCov μ F := by
  obtain ⟨i,u⟩ := inverse_mean (μ:=μ) k r
  obtain ⟨j,v⟩ := row_variance (μ:=μ) k
  have l := integral_mono (μ:=white ι)
    (show Integrable (fun g => 2*t*(-Real.log (rowMass μ F g))) _ from
      (row_log_int k).neg.const_mul _)
    (show Integrable (fun g => t^2*invMass μ F g + (rowMass μ F g-1)^2) _ from
      (i.const_mul _).add j)
    (fun g => inverse_trick (expo_pos (noise_tame k g)) (inverse_point k g) ht)
  rw [integral_const_mul,integral_neg,integral_add (i.const_mul _) j,integral_const_mul,v] at l
  exact l.trans (add_le_add (mul_le_mul_of_nonneg_left u (sq_nonneg _)) le_rfl)

-- REPORTS
end SK
end
end
#check SK.row_variance
#print axioms SK.row_variance
#check SK.row_log_int
#print axioms SK.row_log_int
#check SK.wick_nonpos
#print axioms SK.wick_nonpos
#check SK.tested_loss
#print axioms SK.tested_loss
