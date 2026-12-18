module

public import Paper3.VertexTransfer
public import Paper3.PeakLipschitz
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
variable {β : ℝ}

theorem count_static (hβ : 0 ≤ β) (t : ℝ) (g : Couplings n p) :
    Y t g * Real.exp (β*(n*t)) / 2^n ≤ Z β 0 g := by
  rw [Z_static,Y,sum_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  unfold hit
  split
  next h =>
    rw [one_mul,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left h hβ
  rw [zero_mul]
  exact (Real.exp_pos _).le

theorem many_static (p : ℕ) (ht : 0 ≤ t) (hβ : 0 ≤ β) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ g ∈ many n p t, n*(β*t-t^2-u) ≤ Real.log (Z β 0 g) := by
  filter_upwards [mean_lower p ht (half_pos hu),
    (decay (half_pos hu)).eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n h he
  intro g hg
  have hc : Real.exp (n*(Real.log 2-t^2-u)) ≤ Y t g := by
    refine le_trans ?_ ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)).trans hg)
    rw [show n*(Real.log 2-t^2-u) = n*(Real.log 2-t^2-u/2)+ -(n*(u/2)) by ring,Real.exp_add]
    exact (mul_le_mul_of_nonneg_left he.le (Real.exp_pos _).le).trans_eq (by ring)
  have hz : Real.exp (n*(β*t-t^2-u)) ≤ Z β 0 g := by
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) (by positivity)).trans (count_static hβ t g))
    rw [show (2:ℝ)^n = Real.exp (n*Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)],← Real.exp_add,← Real.exp_sub]
    congr 1; ring
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hz

theorem Guard.static (hg : Guard p t 0) (ht : 0 ≤ t) (hβ : 0 ≤ β) :
    β*t-t^2 ≤ lower β 0 p :=
  hg.transfer ht (fun _ g => Real.log (Z β 0 g)) (fun _ hn => static_centered hn p hβ)
    (fun _ hu => many_static p ht hβ hu) (Thermo.pressure_bounds p hβ le_rfl).1

theorem Guard.maximum (hg : Guard p t 0) (ht : 0 ≤ t) :
    t ≤ liminf (fun n => maximum n p) atTop := by
  apply hg.transfer ht (fun _ => peak) (fun _ hn => peak_centered hn p)
  · intro u hu
    filter_upwards [mean_lower p ht zero_lt_one] with n h
    intro g he
    exact (mul_le_mul_of_nonneg_left (sub_le_self t hu.le) (Nat.cast_nonneg n)).trans
      (many_peak ((Real.exp_pos _).trans_le h) g he)
  refine ⟨a,?_⟩
  change ∀ᶠ n : ℕ in atTop, High.maximum n p ≤ a
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact peak_upper hn p

theorem high_vertices :
    ∀ᶠ p : ℕ in atTop, 0 < edge p ∧ edge p < a ∧
      edge p ≤ liminf (fun n => maximum n p) atTop ∧
      limsup (fun n : ℕ => Real.log (momentRatio n p a)/n) atTop ≤ err p ∧
      ∀ t : ℝ, 0 < t → t ≤ edge p →
        Tendsto (fun n : ℕ => Real.log (mean n p t)/n) atTop (𝓝 (Real.log 2-t^2)) ∧
        Tendsto (fun n : ℕ => Real.log (momentRatio n p t)/n) atTop (𝓝 0) ∧
        (∀ u : ℝ, 0 < u → ∀ᶠ n : ℕ in atTop, Real.exp (-(n*u)) ≤ chance n p t) ∧
        ∀ β : ℝ, 0 ≤ β → β*t-t^2 ≤ lower β 0 p := by
  filter_upwards [ready] with p hp
  have h := hp.close.1
  refine ⟨h,hp.domain.2,(hp.exact h.le le_rfl).maximum h.le,hp.guarded.ratio_limsup a_pos.le,?_⟩
  intro t ht hu
  have hg := hp.exact ht.le hu
  refine ⟨mean_rate p ht.le,hg.ratio_rate ht.le,?_,fun _ => hg.static ht.le⟩
  intro u hu
  simpa only [zero_add] using hg.chance_lower ht.le hu
end Paper3.High
