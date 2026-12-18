module

public import Paper3.Orientation
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {A : Spin n → Prop} {R : ℕ}
def downward (A : Spin n → Prop) (u v : Spin n → ℝ) :=
  ∑ x, ∑ i, (if down A x i then |u x| else 0) * |v (flip i x)|

theorem down_estimate (h : narrow A R) (u v : Spin n → ℝ) :
    downward A u v ≤ Real.sqrt (n*(R:ℝ)) * Real.sqrt (energy u * energy v) := by
  have hu := energy_nn u
  have hv := energy_nn v
  have hc := sum_mul_sq_le_sq_mul_sq univ
    (fun z : Spin n × Fin n => if down A z.1 z.2 then |u z.1| else 0)
    (fun z => |v (flip z.2 z.1)|)
  simp only [Fintype.sum_prod_type,reverse_energy] at hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  exact hc.trans ((mul_le_mul_of_nonneg_right (down_energy h u)
    (by positivity : (0:ℝ) ≤ n*energy v)).trans_eq (by ring))

def applyMask (M : Spin n → Fin n → Prop) (v : Spin n → ℝ) (x : Spin n) :=
  ∑ i, if M x i then v (flip i x) else 0

theorem masked (h : narrow A R) {M : Spin n → Fin n → Prop}
    (hs : ∀ x i, M x i → incident A x i) (u v : Spin n → ℝ) :
    |∑ x, u x*applyMask M v x| ≤ 2*Real.sqrt (n*(R:ℝ)) * Real.sqrt (energy u*energy v) := by
  have hh : |∑ x, u x*applyMask M v x| ≤ downward A u v + downward A v u := by
    unfold downward
    rw [← switch (fun x i => (if down A x i then |v x| else 0)*|u (flip i x)|),
      ← sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro x _
    rw [applyMask,mul_sum,← sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [flip_flip i x]
    by_cases he : M x i
    · rw [if_pos he,abs_mul]
      rcases down_or x i (hs x i he) with h₁|h₁
      · rw [if_pos h₁]
        apply le_add_of_nonneg_right
        split <;> positivity
      rw [if_pos h₁,mul_comm |v (flip i x)|]
      apply le_add_of_nonneg_left
      split <;> positivity
    rw [if_neg he,mul_zero,abs_zero]
    split_ifs <;> positivity
  have hv := down_estimate h v u
  rw [mul_comm (energy v)] at hv
  linarith [down_estimate h u v]

theorem op_bound (h : narrow A R) {M : Spin n → Fin n → Prop}
    (hs : ∀ x i, M x i → incident A x i) (v : Spin n → ℝ) :
    Real.sqrt (energy (applyMask M v)) ≤ 2*Real.sqrt (n*(R:ℝ))*Real.sqrt (energy v) := by
  have hh := masked h hs (applyMask M v) v
  simp_rw [← sq] at hh
  change |energy (applyMask M v)| ≤ _ at hh
  rw [abs_of_nonneg (energy_nn _),Real.sqrt_mul (energy_nn _)] at hh
  have hv := energy_nn (applyMask M v)
  rcases hv.eq_or_lt with hz|hz
  · rw [← hz,Real.sqrt_zero]; positivity
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hz)
  rw [Real.mul_self_sqrt hv]
  exact hh.trans_eq (by ring)

theorem both_bounds (h : narrow A R) (v : Spin n → ℝ) :
    Real.sqrt (energy (applyMask (incident A) v)) ≤ 2*Real.sqrt (n*(R:ℝ))*Real.sqrt (energy v) ∧
    Real.sqrt (energy (applyMask (fun x i => A (flip i x)) v)) ≤
      2*Real.sqrt (n*(R:ℝ))*Real.sqrt (energy v) :=
  ⟨op_bound h (fun _ _ => id) v,op_bound h (fun _ _ => Or.inr) v⟩

theorem incident_form (h : narrow A R) (v : Spin n → ℝ) :
    (∑ x, v x*applyMask (incident A) v x) ≤ 2*Real.sqrt (n*(R:ℝ))*energy v := by
  have hh := masked h (M:=incident A) (fun _ _ => id) v v
  rw [Real.sqrt_mul_self (energy_nn _)] at hh
  exact (le_abs_self _).trans hh
end Paper3.Cut
