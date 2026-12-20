module
public import SKFTerminalJet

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


def squareJet (F : ℝ → ℝ) (x u : ℝ) :=
  |u| ≤ 1 ∧ ∀ y : ℝ, |F (x+y)-F x-u*y| ≤ 7*y^2

def squareSmooth (F : ℝ → ℝ) := ∀ x, squareJet F x (deriv F x)

theorem square_jet_deriv {x : ℝ} (h : squareJet F x u) : HasDerivAt F u x := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_dist_tendsto_zero]
  have g : Tendsto (fun t : ℝ => 7 * |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous (fun t : ℝ => 7 * |t|) by fun_prop).continuousWithinAt
      (x:=0) (s:={0}ᶜ)).tendsto
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ g
  filter_upwards [jet_near] with t a
  rw [Real.dist_eq,smul_eq_mul,←div_eq_inv_mul,show (F (x+t)-F x)/t-u = (F (x+t)-F x-u*t)/t
    by rw [sub_div _ (u*t),mul_div_cancel_right₀ _ a.1],abs_div,div_le_iff₀ (abs_pos.mpr a.1),
    mul_assoc,←sq,sq_abs]
  exact h.2 t

theorem spatial_square (h : Spatial F d) (p : d ∈ Set.Icc (0:ℝ) 1) :
    squareSmooth (deriv F) := by
  obtain ⟨v,b⟩ := curvature_lip h p
  intro x
  refine ⟨jet_curvature h.smooth x,fun y => ?_⟩
  let U := fun t => deriv F t - deriv (deriv F) x * t
  have e (t) : HasDerivAt U (deriv (deriv F) t - deriv (deriv F) x) t := by
    simpa only [U,Pi.sub_def,mul_one] using
      (h.twice t).hasDerivAt.sub ((hasDerivAt_id' t).const_mul (deriv (deriv F) x))
  have l (t) (ht : t ∈ Metric.closedBall x |y|) : ‖deriv U t‖ ≤ 7*|y| := by
    rw [(e t).deriv]
    have z := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ)
      (f:=deriv (deriv F)) (fun u _ => v u) (fun u _ => (Real.norm_eq_abs _).trans_le (b u))
      convex_univ (Set.mem_univ x) (Set.mem_univ t)
    exact z.trans (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall,dist_eq_norm] using ht)
      (by norm_num))
  have k := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Metric.closedBall x |y|)
    (f:=U) (fun t _ => (e t).differentiableAt) l (convex_closedBall _ _)
    (Metric.mem_closedBall_self (abs_nonneg y)) (show x+y ∈ Metric.closedBall x |y| by
      simp [Metric.mem_closedBall])
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_left,mul_assoc,←sq,sq_abs] at k
  convert k using 2
  unfold U; ring

theorem heat_square (h : heatSmooth F) : squareSmooth F := by
  intro x
  refine ⟨(h x).1,fun y => ?_⟩
  by_cases e : |y| ≤ 1
  · have v := jet_secant (h x) e
    rw [abs_of_nonneg v.1,mul_comm 7]
    exact v.2.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  have g : ∀ t, DifferentiableAt ℝ F t := fun t => (jet_slope (h t)).differentiableAt
  have j := Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ)
    (f:=F) (fun u _ => g u) (fun u _ => (Real.norm_eq_abs _).trans_le (h u).1)
    convex_univ (Set.mem_univ x) (Set.mem_univ (x+y))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,add_sub_cancel_left] at j
  apply (abs_sub _ _).trans
  rw [abs_mul]
  nlinarith [mul_le_of_le_one_left (abs_nonneg y) (h x).1,sq_abs y]
-- REPORTS
end SK
end
end
#check SK.square_jet_deriv
#print axioms SK.square_jet_deriv
#check SK.spatial_square
#print axioms SK.spatial_square
#check SK.heat_square
#print axioms SK.heat_square
