module
public import SKRGaussianWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {l : ℕ} {J : Sample n}

theorem ratio_error {x y z w : ℝ} (h : |x| ≤ y) (a : 0 < y) (b : 1 ≤ w) :
    (x / y - z / w)^2 ≤ 2*((x-z)^2 + (y-w)^2) := by
  have u : |x/y| ≤ 1 := by rw [abs_div,abs_of_pos a,div_le_one a]; exact h
  have v : 0 < w := by linarith
  have q : |x/y-z/w| ≤ |x-z| + |y-w| := by
    have e : x/y-z/w = ((x-z)-(x/y)*(y-w))/w := by field_simp;ring
    rw [e,abs_div,abs_of_pos v]
    refine (div_le_self (abs_nonneg _) b).trans ((abs_sub ..).trans ?_)
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) u)
  have t := sq_le_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)) |>.mpr q
  rw [sq_abs] at t
  exact t.trans (by nlinarith [sq_nonneg (|x-z|-|y-w|),sq_abs (x-z),sq_abs (y-w)])

def drawMeanOf (f : P → ℝ) (z : Fin l → P) := (∑ i, f (z i)) / l

theorem drawMean_tame (f₀ : Tame f) (l : ℕ) : Tame (drawMeanOf (l:=l) f) := by
  unfold drawMeanOf
  simp only [div_eq_mul_inv]
  exact tame_mul (many_tame l f₀) (tame_const _)

omit [MeasurableSpace P] in
theorem draw_positive [NeZero l] (f₀ : ∀ p, 0 < f p) (z : Fin l → P) : 0 < drawMeanOf f z := by
  unfold drawMeanOf
  exact div_pos (sum_pos (fun i _ => f₀ (z i)) univ_nonempty) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne l)))

omit [MeasurableSpace P] in
theorem draw_dom (e : ∀ p, |f p| ≤ g p) (z : Fin l → P) :
    |drawMeanOf f z| ≤ drawMeanOf g z := by
  rw [drawMeanOf,drawMeanOf,abs_div,abs_of_nonneg (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun i _ => e (z i)))) (Nat.cast_nonneg _)

def drawRatio (f g : P → ℝ) (z : Fin l → P) := drawMeanOf f z / drawMeanOf g z

theorem draw_ratio_core [NeZero l] (u : Tame f) (v : Tame g)
    (e : ∀ p, |f p| ≤ g p) (b : ∀ p, 0 < g p) :
    Tame (drawRatio (l:=l) f g) ∧ ∀ z : Fin l → P, |drawRatio f g z| ≤ 1 := by
  have r (z : Fin l → P) : |drawRatio f g z| ≤ 1 := by
    rw [drawRatio,abs_div,abs_of_pos (draw_positive b z),div_le_one (draw_positive b z)]
    exact draw_dom e z
  exact ⟨⟨(drawMean_tame u l).1.div (drawMean_tame v l).1,1,r⟩,r⟩

-- REPORTS
end SK
end
end
#check SK.ratio_error
#print axioms SK.ratio_error
#check SK.drawMean_tame
#print axioms SK.drawMean_tame
#check SK.draw_positive
#print axioms SK.draw_positive
#check SK.draw_dom
#print axioms SK.draw_dom
#check SK.draw_ratio_core
#print axioms SK.draw_ratio_core
