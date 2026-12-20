module
public import SKTGaussianTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def treeArity (x : ℝ) := ⌈Real.exp (x^2/2)⌉₊

theorem arity_pos (x : ℝ) : 0 < treeArity x := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem arity_lb (x : ℝ) : Real.exp (x^2/2) ≤ (treeArity x : ℝ) := Nat.le_ceil _

theorem arity_log (x : ℝ) : Real.log (treeArity x) ≤ x^2/2+1 := by
  have a := arity_pos x
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans
    (by nlinarith [Real.one_le_exp (x:=x^2/2) (by positivity),Real.add_one_le_exp 1])

theorem arity_zero : treeArity 0 = 1 := by simp [treeArity]

theorem draw_tail_cost {h x : ℝ} (a : 0 ≤ h) (v : x = h+2) :
    (white (Fin (treeArity x))).real (lowCube (treeArity x) h) * h ≤ tailUnit⁻¹ := by
  let b := treeArity x
  let y := (b:ℝ) * (tailUnit * Real.exp (-(h+1)^2/2))
  have z : tailUnit * h ≤ y := by
    calc
      tailUnit * h ≤ tailUnit * Real.exp (x^2/2+ -(h+1)^2/2) := by
        apply mul_le_mul_of_nonneg_left _ tail_positive.le
        apply le_trans _ (Real.add_one_le_exp _)
        rw [v]; nlinarith
      _ = Real.exp (x^2/2) * (tailUnit * Real.exp (-(h+1)^2/2)) := by
        rw [Real.exp_add]; ring
      _ ≤ y := mul_le_mul_of_nonneg_right (arity_lb x)
        (mul_nonneg tail_positive.le (Real.exp_pos _).le)
  apply le_trans (mul_le_mul_of_nonneg_right (lowCube_bound b a) a)
  rw [mul_neg,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _),← div_eq_inv_mul,
    le_div_iff₀ tail_positive, mul_comm h]
  exact z.trans ((by linarith : y ≤ y+1).trans (Real.add_one_le_exp _))

def drawFee := ∫ z, |z| ∂gaussianReal 0 1

theorem draw_capture (b : ℕ) [NeZero b] (h : ℝ) :
    h - (white (Fin b)).real (lowCube b h) * h - drawFee ≤ drawMean b := by
  let S := lowCube b h
  have m : MeasurableSet S := lowCube_meas b h
  have j := (integrable_const (μ:=white (Fin b)) h).indicator m
  have u := (white_int (0 : Fin b)).abs
  have q := integral_mono (f:=fun z => h - S.indicator (fun _ => h) z - |z 0|)
    (((integrable_const h).sub j).sub u) (draw_int b) (fun z => by
      dsimp only
      by_cases e : z ∈ S
      · rw [Set.indicator_of_mem e]
        linarith [draw_lower z 0,neg_le_abs (z 0)]
      rw [Set.indicator_of_notMem e]
      have p : h < maxDraw z := lt_of_not_ge fun a => e
        (fun i _ => (draw_lower z i).trans a)
      linarith [abs_nonneg (z 0)])
  have j₁ : Integrable (fun z => h - S.indicator (fun _ => h) z) (white (Fin b)) := (integrable_const h).sub j
  rw [integral_sub j₁ u, integral_sub (integrable_const _) j,
    integral_const,probReal_univ,one_smul,integral_indicator_const _ m,smul_eq_mul,
    show (∫ z, |z 0| ∂white (Fin b)) = drawFee from sampled_integral (measurePreserving_eval (fun _ : Fin b => gaussianReal 0 1) 0)
      (g:=fun z => |z|) (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable] at q
  rw [draw_mean]; exact q

-- REPORTS
end SK
end
end
#check SK.arity_pos
#print axioms SK.arity_pos
#check SK.arity_lb
#print axioms SK.arity_lb
#check SK.arity_log
#print axioms SK.arity_log
#check SK.arity_zero
#print axioms SK.arity_zero
#check SK.draw_tail_cost
#print axioms SK.draw_tail_cost
#check SK.draw_capture
#print axioms SK.draw_capture
