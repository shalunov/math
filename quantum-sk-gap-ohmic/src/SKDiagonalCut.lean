module
public import SKBathRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem energy_tail (hn : 0 < n) (x : Cube n) {u : ℝ} (hu : |u|=1) :
    (disorder n).real {g | 3*n ≤ -u*energy g x} ≤ Real.exp (-(2*n)) := by
  have i := linear_integrable (fieldCoeff u x)
  have r := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) i (Real.exp (3*n))
  simp only [Real.exp_le_exp,← exponent] at r
  have w := laplace (fieldCoeff u x)
  simp only [sq] at w
  rw [contraction hn,show u^2=1 by rw [← sq_abs,hu,one_pow]] at w
  simp only [← exponent] at w
  rw [← mul_le_mul_iff_right₀ (Real.exp_pos (3*n)),← Real.exp_add]
  refine r.trans (w.trans_le (Real.exp_le_exp.mpr ?_))
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (overlap_le hn x x) 2)
    (show 0 ≤ (n:ℝ) by positivity)
  rw [sq_abs,one_pow] at a
  nlinarith

def energyOut (n : ℕ) := {g : Sample n | ∃ x, 3*n < |energy g x|}

theorem energy_out_le (hn : 0 < n) :
    (disorder n).real (energyOut n) ≤ 2 * Real.exp (-(n:ℝ)) := by
  let F := fun x : Cube n => {g : Sample n | 3*n ≤ -(1:ℝ)*energy g x} ∪
    {g | 3*n ≤ -(-1:ℝ)*energy g x}
  have b : energyOut n ⊆ ⋃ x, F x := by
    rintro g ⟨x,h⟩
    refine Set.mem_iUnion.mpr ⟨x,?_⟩
    simp only [F,Set.mem_union,Set.mem_ofPred_eq,neg_neg,one_mul,neg_mul]
    rw [abs_eq_max_neg,lt_max_iff] at h
    exact h.symm.imp le_of_lt le_of_lt
  refine (measureReal_mono b (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le F).trans ((Finset.sum_le_sum (fun x _ =>
      (measureReal_union_le _ _).trans (add_le_add (energy_tail hn x (u:=1) (by norm_num))
        (energy_tail hn x (u:=-1) (by norm_num))))).trans ?_))
  rw [sum_const,Finset.card_univ,nsmul_eq_mul,← two_mul,mul_left_comm]
  have a : (Fintype.card (Cube n):ℝ) ≤ Real.exp n := by
    simp only [Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
    rw [← mul_one (n:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right a (Real.exp_pos _).le).trans_eq ?_)
    (by norm_num)
  rw [← Real.exp_add,show (n:ℝ) + -(2*n) = -n by ring]

theorem small_action {g : Sample n} (h : g ∉ energyOut n) (hb : 0 < β) (p : History n) :
    |Gaction β g p| ≤ β*(3*n) := by
  rw [action_integral,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=β*(3*n)) ?_).trans_eq (by simp)
  filter_upwards with t
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos hb]
  exact mul_le_mul_of_nonneg_left (le_of_not_gt fun a => h ⟨_,a⟩) hb.le

-- REPORTS
end SK
end
end
#check SK.energy_tail
#print axioms SK.energy_tail
#check SK.energy_out_le
#print axioms SK.energy_out_le
#check SK.small_action
#print axioms SK.small_action
