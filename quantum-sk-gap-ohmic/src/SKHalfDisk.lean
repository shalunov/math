module
public import SKOptimize

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex Set
def upper (R : ℝ) := {z : ℂ | 0 < z.im ∧ ‖z‖ < R}

theorem upper_open (R : ℝ) : IsOpen (upper R) :=
  (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_norm continuous_const)

theorem upper_closed (R : ℝ) :
    closure (upper R) ⊆ {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R} :=
  closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩)
    ((isClosed_le continuous_const continuous_im).inter
      (isClosed_le continuous_norm continuous_const))

theorem half_max {R c : ℝ} (hr : 1 < R) (hc : 0 < c) (m : ℕ) {f : ℂ → ℂ}
    (hd : DiffContOnCl ℂ f (upper R)) (hb : ∀ z ∈ closure (upper R), ‖f z‖ ≤ 1)
    (hx : ∀ x : ℝ, |x| ≤ R → ‖f x * multB c R m x‖ ≤ 8) :
    ‖f I‖ ≤ 8 * Real.exp (-(c * (barrier R m I).re)) := by
  have hm : DiffContOnCl ℂ (fun z => f z * multB c R m z) (upper R) :=
    ⟨hd.differentiableOn.mul (fun z h => (mult_diff c R m h.1.le).differentiableWithinAt),
      hd.continuousOn.mul (fun z h =>
        (mult_diff c R m (upper_closed R h).1).continuousAt.continuousWithinAt)⟩
  have hB : Bornology.IsBounded (upper R) := (show Bornology.IsBounded (Metric.ball (0:ℂ) R) from Metric.isBounded_ball).subset
    (fun z hz => Metric.mem_ball.mpr (by rw [dist_zero_right];exact hz.2))
  have hI : I ∈ closure (upper R) := subset_closure (by simp [upper,hr])
  rw [Real.exp_neg,←div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),←mult_norm,←norm_mul]
  refine norm_le_of_forall_mem_frontier_norm_le hB hm ?_ hI
  intro z hz
  have h := upper_closed R hz.1
  rcases h.1.eq_or_lt with he|hi
  · have e : (z.re:ℂ) = z := Complex.ext rfl (by simpa)
    exact e ▸ hx z.re ((abs_re_le_norm z).trans h.2)
  have he : ‖z‖ = R := h.2.eq_or_lt.resolve_right fun lt =>
    hz.2 ((upper_open R).interior_eq.symm ▸ (show z ∈ upper R from ⟨hi,lt⟩))
  rw [norm_mul,mult_norm]
  have e := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos hc.le (barrier_arc hr m h.1 he))
  exact (mul_le_mul (hb z hz.1) e (Real.exp_pos _).le zero_le_one).trans (by norm_num)

theorem continue_at_i {R c : ℝ} (hr : 1 < R) (hc : 0 < c) {f : ℕ → ℂ → ℂ}
    (hd : ∀ n, 0 < n → DiffContOnCl ℂ (f n) (upper R))
    (hb : ∀ n, 0 < n → ∀ z ∈ closure (upper R), ‖f n z‖ ≤ 1)
    (hx : ∀ m : ℕ, ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ R → ‖f n x * multB c R m x‖ ≤ 8) :
    Tendsto (fun n => f n I) atTop (𝓝 0) := by
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((barrier_diverges hr).const_mul_atTop hc)).const_mul 8
  rw [mul_zero] at h
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  obtain ⟨m,hm⟩ := (h.eventually (gt_mem_nhds he)).exists
  filter_upwards [hx m,eventually_gt_atTop 0] with n hn hn'
  rw [dist_zero_right]
  exact (half_max hr hc m (hd n hn') (hb n hn') hn).trans_lt hm

-- REPORTS
end SK
end
end
#check SK.upper_open
#print axioms SK.upper_open
#check SK.upper_closed
#print axioms SK.upper_closed
#check SK.half_max
#print axioms SK.half_max
#check SK.continue_at_i
#print axioms SK.continue_at_i
