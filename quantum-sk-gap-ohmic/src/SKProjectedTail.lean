module
public import SKMixTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem cost_disjunction (θ x z w : ℝ) (l : |x/w| ≤ 1) :
    θ/w*(x*x-x*z) ≤ θ*(x-z) ∨ θ/w*(x*x-x*z) ≤ θ*(z-x) := by
  have u : θ/w*(x*x-x*z) ≤ |θ*(x-z)| := by
    rw [show θ/w*(x*x-x*z) = (x/w)*(θ*(x-z)) by ring]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) l)
  rwa [abs_eq_max_neg,le_max_iff,← mul_neg,neg_sub] at u

theorem cross_mgf {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
    (x z : P → ℝ) (θ w b : ℝ) (a : Tame x) (c : Tame z) (l : ∀ p, |x p/w| ≤ 1)
    (u : (∫ p, Real.exp (θ*(x p-z p)) ∂μ) ≤ b)
    (v : (∫ p, Real.exp (θ*(z p-x p)) ∂μ) ≤ b) :
    (∫ p, Real.exp (θ/w*(x p*x p - x p*z p)) ∂μ) ≤ 2*b :=
  exp_either (tame_mul (tame_const (θ/w)) (tame_sub (tame_mul a a) (tame_mul a c)))
    (tame_mul (tame_const θ) (tame_sub a c)) (tame_mul (tame_const θ) (tame_sub c a))
    (fun p => cost_disjunction θ _ _ _ (l p)) u v

theorem cost_mgf (hn : 0 < n) (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ) (hb : 0 < β)
    (θ : ℝ) : ∀ᵐ y ∂clock2,
    (∫ p, Real.exp (θ/n*filmCost β v p y) ∂gibbsLoops d Γ β) ≤ 2*tiltBill n Γ β θ := by
  have := gibbs_probability d hg hb.le
  filter_upwards [ae_clock] with y hy
  have m (u : ℝ) (e : u ∈ Icc (0:ℝ) 1) : β*u ∈ Icc 0 β :=
    ⟨mul_nonneg hb.le e.1,mul_le_of_le_one_right hb.le e.2⟩
  have a := tame_col (film_tame v β) y.1
  have b := tame_col (film_tame v β) y.2
  unfold filmCost
  exact cross_mgf (μ:=gibbsLoops d Γ β) (fun p => film v p (β*y.1)) (fun p => film v p (β*y.2))
    θ n (tiltBill n Γ β θ) a b (fun p => overlap_le hn (spinPath p (β*y.1)) v)
    (film_mgf d v hg hb θ (m _ hy.1) (m _ hy.2))
    (film_mgf d v hg hb θ (m _ hy.2) (m _ hy.1))


theorem projection_mgf (hn : 0 < n) (d : Cube n → ℝ) (v : Cube n)
    (hg : 0 ≤ Γ) (hb : 0 < β) (θ : ℝ) :
    (∫ p, Real.exp (θ*n*clockVar clock (fun t => overlap (spinPath p (β*t)) v))
      ∂gibbsLoops d Γ β) ≤ 2*tiltBill n Γ β θ := by
  have := gibbs_probability d hg hb.le
  have a := mix_tail (μ:=gibbsLoops d Γ β) (ν:=clock2)
    (f:=fun p y => θ/n*filmCost β v p y)
    (tame_mul (tame_const _) (cost_tame β v)) (cost_mgf hn d v hg hb θ)
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun p => ?_))) a
  change Real.exp (θ*n*clockVar clock (fun t => film v p (β*t)/n)) = _
  rw [integral_const_mul,var_div, var_diff clock (tame_row (film_tame v β) p)]
  unfold filmCost
  congr 1
  field_simp

-- REPORTS
end SK
end
end
#check SK.cost_disjunction
#print axioms SK.cost_disjunction
#check SK.cross_mgf
#print axioms SK.cross_mgf
#check SK.cost_mgf
#print axioms SK.cost_mgf
#check SK.projection_mgf
#print axioms SK.projection_mgf
