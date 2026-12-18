module

public import Paper3.JointTail
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
def Y (t : ℝ) (g : Couplings n p) := ∑ x, hit t x g
def mean (n p : ℕ) (t : ℝ) := ∫ g, Y t g ∂disorder n p
def second (n p : ℕ) (t : ℝ) := ∫ g, (Y t g)^2 ∂disorder n p

theorem cardinality (t : ℝ) (g : Couplings n p) :
    Y t g = ((#{x | n*t ≤ U g x} : ℕ) : ℝ) := by
  unfold Y hit
  rw [sum_boole]

theorem YB (n p : ℕ) (t : ℝ) : Interp.B (Y (n:=n) (p:=p) t) :=
  Interp.B.sum (F:=hit t) (fun x => hit_B p x t)

theorem YsqB (n p : ℕ) (t : ℝ) :
    Interp.B (fun g : Couplings n p => (Y t g)^2) := by
  simp_rw [sq]
  exact (YB n p t).mul (YB n p t)

theorem sum_constant (n : ℕ) (v : ℝ) : (∑ _x : Spin n, Real.exp (-(n*v))) =
    Real.exp (n*(Real.log 2-v)) := by
  rw [sum_const,card_univ,card_spin,nsmul_eq_mul,mul_sub,sub_eq_add_neg,
    Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  norm_cast

theorem mean_sum (n p : ℕ) (t : ℝ) :
    mean n p t = ∑ x, ∫ g, hit t x g ∂disorder n p := by
  exact integral_finsetSum _ fun x _ => (hit_B p x t).int _

theorem mean_lower (p : ℕ) (ht : 0 ≤ t) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, Real.exp (n*(Real.log 2-t^2-d)) ≤ mean n p t := by
  filter_upwards [one_lower p ht hd] with n h
  rw [sub_sub,← sum_constant,mean_sum]
  exact sum_le_sum fun x _ => h x

theorem mean_upper (hn : 0 < n) (p : ℕ) (ht : 0 ≤ t) :
    mean n p t ≤ Real.exp (n*(Real.log 2-t^2)) := by
  rw [← sum_constant,mean_sum]
  exact sum_le_sum fun x _ => one_upper hn p ht x

theorem mean_rate (p : ℕ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => Real.log (mean n p t)/n) atTop (𝓝 (Real.log 2-t^2)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨c,hh,hc⟩ := exists_between hb
    filter_upwards [mean_lower p ht (sub_pos.mpr hc),eventually_gt_atTop 0] with n h hn
    rw [sub_sub_cancel] at h
    have hl := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp] at hl
    exact hh.trans_le ((le_div_iff₀ (by positivity : (0:ℝ)<n)).mpr (by linarith))
  intro b hb
  filter_upwards [mean_lower p ht zero_lt_one,eventually_gt_atTop 0] with n h hn
  have hl := Real.log_le_log ((Real.exp_pos _).trans_le h) (mean_upper hn p ht)
  rw [Real.log_exp] at hl
  exact lt_of_le_of_lt ((div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr (by linarith)) hb
end Paper3.High
