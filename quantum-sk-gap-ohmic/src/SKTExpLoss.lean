module
public import SKTTiltCost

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


variable {σ ε R K L Y J : ℝ}

def flowLoss (B : ℝ) := 80 + 12*B

theorem flow_cost_bound (h : 0 ≤ t) (o : t ≤ ε) (i : ε ≤ 1)
    (c : s^2 ≤ B) (m : 6*B*t ≤ 1) (j : |J| ≤ s^2) (k : |a| ≤ B*t)
    (v : |R-t*J| ≤ t*(s^2*ε)) (l : K ≤ 6*ε*t*s^2) :
    Real.exp (2*a)*(Real.exp K - 1 + 2*R) ≤ 2*t*J + flowLoss B * ε*t*s^2 := by
  have n := (sq_nonneg s).trans c
  have p := h.trans o
  have x : |2*a| ≤ 2*B*ε := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [k,mul_le_mul_of_nonneg_left o n]
  have y : |2*a| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [k,m,mul_nonneg n h]
  have z := exp_small y
  have g := (abs_le.mp z).2
  have f : 6*ε*t*s^2 ≤ 1 := by
    rw [show 6*ε*t*s^2 = 6*s^2*t*ε by ring]
    exact (mul_le_of_le_one_right (by positivity) i).trans
      (le_trans (mul_le_mul_of_nonneg_right (by linarith : 6*s^2 ≤ 6*B) h) m)
  have u := (abs_le.mp (exp_small (t:=6*ε*t*s^2)
    (by rwa [abs_of_nonneg (by positivity : 0 ≤ 6*ε*t*s^2)]))).2
  rw [abs_of_nonneg (by positivity : 0 ≤ 6*ε*t*s^2)] at u
  have w : Real.exp K-1+2*R-2*t*J ≤ 20*ε*t*s^2 := by
    linarith only [u,Real.exp_le_exp.mpr l,(abs_le.mp v).2]
  have w' := (mul_le_mul_of_nonneg_left w (Real.exp_pos (2*a)).le).trans
    (mul_le_mul_of_nonneg_right (show Real.exp (2*a) ≤ 4 by linarith) (by positivity))
  have b : (Real.exp (2*a)-1)*J ≤ 6*B*ε*s^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (by linarith only [z,x]) j (abs_nonneg _) (by positivity)
  unfold flowLoss
  linarith only [w',mul_le_mul_of_nonneg_left b h]

-- REPORTS
end SK
end
end
#check SK.flow_cost_bound
#print axioms SK.flow_cost_bound
