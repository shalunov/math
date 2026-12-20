module
public import SKFClosedJet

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


variable {U : ℕ → ℝ → ℝ} {s x d : ℕ → ℝ}
local notation "ν" => gaussianReal (0:ℝ) 1

theorem zoom_square (p : ∀ n, 0 < s n) (q : Tendsto s atTop (𝓝 0))
    (a : ∀ n, squareSmooth (U n))
    (e : Tendsto (fun n => deriv (U n) (x n)) atTop (𝓝 u)) (y : ℝ) :
    Tendsto (fun n => zoom (U n) (s n) (x n) y) atTop (𝓝 (u*y)) := by
  have c : Tendsto (fun n => 7*s n*y^2) atTop (𝓝 0) := by simpa using (q.const_mul 7).mul_const (y^2)
  have l : Tendsto (fun n => zoom (U n) (s n) (x n) y - deriv (U n) (x n)*y) atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg) _ c
    intro n
    rw [Real.dist_eq,sub_zero,zoom,div_sub' (p n).ne',abs_div,abs_of_pos (p n),
      div_le_iff₀ (p n)]
    rw [show s n * (deriv (U n) (x n) * y) = deriv (U n) (x n)*(s n*y) by ring]
    exact ((a n (x n)).2 (s n*y)).trans_eq (by ring)
  simpa using l.add (e.mul_const y)

theorem tilt_blowup (p : ∀ n, 0 < s n) (q : Tendsto s atTop (𝓝 0))
    (a : ∀ n, squareSmooth (deriv (U n))) (j : ∀ n, unitSlope (U n))
    (m : ∀ n, Measurable (U n)) (h : ∀ n, d n ∈ Set.Icc (0:ℝ) 1)
    (e : Tendsto (fun n => deriv (deriv (U n)) (x n)) atTop (𝓝 u)) (l : ℕ) :
    Tendsto (fun n => ∫ y, zoom (deriv (U n)) (s n) (x n) y ^ l
      ∂heatDraw (U n) (d n) (s n) (x n)) atTop (𝓝 (∫ y, (u*y)^l ∂ν)) := by
  let V := fun n y => U n (x n+s n*y) - U n (x n)
  let W := fun n => zoom (deriv (U n)) (s n) (x n)
  have mv (n) : Measurable (V n) := by unfold V; fun_prop
  have mw (n) : Measurable (W n) := by unfold W zoom; fun_prop
  have b (n y) : |d n*V n y| ≤ s n*|y| := by
    rw [abs_mul,abs_of_nonneg (h n).1]
    apply (mul_le_of_le_one_left (abs_nonneg _) (h n).2).trans
    have o := zoom_unit (j n) (p n) (x n) y
    rw [zoom,abs_div,abs_of_pos (p n),div_le_iff₀ (p n),mul_comm |y|] at o
    exact o
  have i : lightLog ν abs := by simpa using abs_scaled_light 1
  have r (k : ℕ) : Tendsto (fun n => ∫ y, Real.exp (d n*V n y)*W n y^k ∂ν) atTop
      (𝓝 (∫ y, (u*y)^k ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => |y| ^ k * Real.exp (1*|y|))
      ?_ ?_ (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (light_interior i 1) k) ?_
    · filter_upwards with n
      exact ((measurable_const.mul (mv n)).exp.mul ((mw n).pow_const _)).aestronglyMeasurable
    · filter_upwards [q.eventually (gt_mem_nhds zero_lt_one)] with n hn
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_mul,abs_pow,Real.abs_exp,mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (zoom_unit (square_unit (a n)) (p n) _ _) _)
        (Real.exp_le_exp.mpr (((le_abs_self _).trans (b n y)).trans
          (mul_le_mul_of_nonneg_right hn.le (abs_nonneg _)))) (Real.exp_pos _).le (by positivity)
    filter_upwards with y
    have z : Tendsto (fun n => d n*V n y) atTop (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa [Real.dist_eq] using b n y)
        (by simpa using q.mul_const |y|)
    simpa using z.rexp.mul ((zoom_square p q a e y).pow k)
  have z := r 0
  simp only [pow_zero,mul_one,integral_const,probReal_univ,one_smul] at z
  have y := (r l).div z one_ne_zero
  rw [div_one] at y
  refine y.congr' (Eventually.of_forall fun n => ?_)
  have v := zoom_light (m n) (j n) (p n) (x n)
  have t : lightLog ν (V n) := by
    have w : V n = fun z => s n*zoom (U n) (s n) (x n) z := by
      funext z;rw [zoom,mul_div_cancel₀ _ (p n).ne']
    rw [w]
    refine ⟨measurable_const.mul v.1,fun c => ?_⟩
    simp_rw [←mul_assoc];exact v.2 _
  have h' : lightLog ν (fun z => U n (x n+s n*z)) := by
    simpa only [V,sub_add_cancel] using light_add t (light_const _ (U n (x n)))
  simp only [Pi.div_apply,heatDraw]
  rw [←shift_tilt h' (d n) (-U n (x n))]
  change _ = ∫ y, W n y ^ l ∂logTilt ν (d n) (V n)
  rw [tilt_test t,freeMoment,←log_draw_mgf t]
-- REPORTS
end SK
end
end
#check SK.zoom_square
#print axioms SK.zoom_square
#check SK.tilt_blowup
#print axioms SK.tilt_blowup
