module
public import SKTStepSecant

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

theorem tilt_ceil {M : ℝ → ℝ} (a : d ∈ Set.Icc (0:ℝ) 1) (b : B ∈ Set.Icc (0:ℝ) 1)
    (o : 0 ≤ t) (c : t ≤ 1/2) (l : t ≤ ε) (u : |J| ≤ s^2)
    (e : p = (1-t)*d+t*B)
    (v : ∀ r ∈ Set.Icc (0:ℝ) 1, |M ((1-r)*d+r*B)-M d-r*J| ≤ r*(s^2*ε)) :
    tiltCost M d p ≤ 6*ε*t*s^2 := by
  have m : p ∈ Set.Icc (0:ℝ) 1 := e.symm ▸ (show (1-t)*d+t*B ∈ Set.Icc (0:ℝ) 1 from
    convex_Icc (0:ℝ) 1 a b (by linarith : 0 ≤ 1-t) o (sub_add_cancel ..))
  have r : 2*p-d = (1-2*t)*d+2*t*B := by rw [e];ring
  have n : 2*p-d ∈ Set.Icc (0:ℝ) 1 := by
    rw [r];exact convex_Icc (0:ℝ) 1 a b (by linarith : 0 ≤ 1-2*t) (by positivity : 0 ≤ 2*t) (sub_add_cancel ..)
  have q := v t ⟨o,by linarith⟩
  have w := v (2*t) ⟨by positivity,by linarith⟩
  rw [← e] at q
  rw [← r] at w
  have h : 0 ≤ ε := o.trans l
  have i : |p-d| ≤ ε := by
    rw [e,show (1-t)*d+t*B-d=t*(B-d) by ring,abs_mul,abs_of_nonneg o]
    exact (mul_le_of_le_one_right o (show |B-d| ≤ 1 by
      rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2])).trans l
  have z : (p-d)*J ≤ ε*s^2 := (le_abs_self ((p-d)*J)).trans (by rw [abs_mul];exact mul_le_mul i u (abs_nonneg _) h)
  have h1 := (mul_le_mul_of_nonneg_left (abs_le.mp w).2 n.1).trans
    (mul_le_of_le_one_left (by positivity) n.2)
  have h2 := (mul_le_mul_of_nonneg_left (abs_le.mp q).1 m.1)
  have h3 := mul_le_of_le_one_left (by positivity : 0 ≤ t*(s^2*ε)) m.2
  unfold tiltCost
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left z o]

theorem exp_small (b : |t| ≤ 1) : |Real.exp t - 1| ≤ 3*|t| := by
  have a := exp_jet (show |(1:ℝ)| ≤ 1 by simp) b
  rw [one_mul,jetError] at a
  rw [abs_le]
  have c : t^2*(1/2+|t|) ≤ |t| * (1/2+1) :=
    mul_le_mul (by nlinarith [sq_abs t,abs_nonneg t]) (by linarith) (by positivity) (abs_nonneg _)
  constructor <;> linarith [abs_nonneg t,le_abs_self t,neg_le_abs t,Real.add_one_le_exp t]

-- REPORTS
end SK
end
end
#check SK.tilt_ceil
#print axioms SK.tilt_ceil
#check SK.exp_small
#print axioms SK.exp_small
