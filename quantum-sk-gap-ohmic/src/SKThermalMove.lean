module
public import SKExchange

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Mat ι}

def energySq (F : Frame H) (β : ℝ) (A : Mat ι) :=
  (expect F (pop F β) (star A * A)).re

theorem sq_repr (F : Frame H) (β : ℝ) (A : Mat ι) :
    energySq F β A = ∑ a, ∑ b, pop F β a * ‖F.entry A b a‖^2 := by
  rw [energySq,expect_square,Complex.ofReal_re,Fintype.sum_prod_type];rfl

theorem gap_payment {β T : ℝ} (hb : 0 < β) (ht : 0 < T) (w : ℝ) :
    w^2 ≤ (β⁻¹ + T) * (w * (1 - Real.exp (-β*w))) + (T^2)⁻¹ * w^4 := by
  let d := w * (1 - Real.exp (-β*w))
  have a : 0 ≤ d := by
    by_cases v : 0 ≤ w
    · exact mul_nonneg v (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) v)))
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge v)
        (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
          (by linarith) (le_of_not_ge v))))
  change w^2 ≤ (β⁻¹ + T)*d + _
  by_cases v : w ≤ T
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have e := Real.add_one_le_exp (-β*w)
    have bw : β * w^2 ≤ (1+β*T)*d := by
      rcases le_total w 0 with g|g
      · have h : β*w^2 ≤ d := by
          unfold d
          nlinarith [mul_le_mul_of_nonpos_right e g]
        nlinarith [mul_nonneg (mul_nonneg hb.le ht.le) a]
      · have h : β*w^2 ≤ (1+β*w)*d := by
          have f := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (β*w)) (Real.exp_pos (-β*w)).le
          rw [← Real.exp_add,show β*w + -β*w=0 by ring,Real.exp_zero] at f
          unfold d
          nlinarith [mul_le_mul_of_nonneg_left f g]
        exact h.trans (mul_le_mul_of_nonneg_right
          (by nlinarith) a)
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc,mul_add,mul_inv_cancel₀ hb.ne']
    exact bw
  · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) a) ?_
    rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (show T^2 ≤ w^2 by nlinarith) (sq_nonneg w)]

theorem flow_entry (F : Frame H) (A : Mat ι) (a b : ι) :
    F.entry (bracket H A) b a = ((F.E b - F.E a : ℝ) : ℂ) * F.entry A b a :=
  entry_bracket F A a b

theorem nested_comm (F : Frame H) (β : ℝ) (A : Mat ι) :
    (expect F (pop F β) (star A * bracket H A)).re -
      (expect F (pop F β) (bracket H A * star A)).re =
    ∑ a, ∑ b, (pop F β a - pop F β b) * (F.E b - F.E a) * ‖F.entry A b a‖^2 := by
  rw [Micro.expect_product,expect_diag]
  simp only [Complex.re_sum,Frame.entry, map_mul,map_star,Matrix.mul_apply,star_apply,
    Finset.mul_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro b _
  change ((pop F β a:ℂ) * (star (F.entry A b a) * F.entry (bracket H A) b a)).re -
    ((pop F β b:ℂ) * (F.entry (bracket H A) b a * star (F.entry A b a))).re = _
  rw [flow_entry,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Frame.entry]
  ring


theorem pop_gap (F : Frame H) (β : ℝ) (a b : ι) :
    pop F β b = pop F β a * Real.exp (-β*(F.E b-F.E a)) := by
  rw [pop,pop,div_mul_eq_mul_div,← Real.exp_add]
  congr 2
  ring

theorem thermal_cut [Nonempty ι] (F : Frame H) {β T : ℝ} (hb : 0 < β) (ht : 0 < T)
    (A : Mat ι) :
    energySq F β (bracket H A) ≤
      (β⁻¹ + T) * ((expect F (pop F β) (star A * bracket H A)).re -
        (expect F (pop F β) (bracket H A * star A)).re) +
      (T^2)⁻¹ * energySq F β (bracket H (bracket H A)) := by
  rw [nested_comm,sq_repr,sq_repr]
  simp only [mul_sum]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  simp only [flow_entry,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [pop_gap F β a b]
  have p := mul_le_mul_of_nonneg_left (gap_payment hb ht (F.E b-F.E a))
    (mul_nonneg (pop_nn F β a) (sq_nonneg ‖F.entry A b a‖))
  convert p using 1 <;> ring

theorem sq_nonnegative [Nonempty ι] (F : Frame H) (β : ℝ) (A : Mat ι) :
    0 ≤ energySq F β A := by
  rw [sq_repr]
  exact sum_nonneg fun a _ => sum_nonneg fun _ _ => mul_nonneg (pop_nn F β a) (sq_nonneg _)

theorem weighted_cross [Nonempty ι] (F : Frame H) (β : ℝ) (A B : Mat ι) {u : ℝ}
    (hu : 0 < u) :
    ‖expect F (pop F β) (star A * B)‖ ≤ u * energySq F β A + u⁻¹ * energySq F β B := by
  rw [Micro.expect_product,sq_repr,sq_repr]
  simp only [mul_sum]
  rw [← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pop_nn ..),norm_mul,norm_star]
  rw [mul_left_comm u,mul_left_comm u⁻¹,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (pop_nn ..)
  apply le_of_mul_le_mul_left _ hu
  rw [mul_add,← mul_assoc u u⁻¹,mul_inv_cancel₀ hu.ne']
  nlinarith [sq_nonneg (u * ‖F.entry A b a‖ - ‖F.entry B b a‖),
    mul_nonneg (mul_nonneg hu.le (norm_nonneg (F.entry A b a))) (norm_nonneg (F.entry B b a))]

-- REPORTS
end SK
end
end
#check SK.sq_repr
#print axioms SK.sq_repr
#check SK.gap_payment
#print axioms SK.gap_payment
#check SK.flow_entry
#print axioms SK.flow_entry
#check SK.nested_comm
#print axioms SK.nested_comm
#check SK.pop_gap
#print axioms SK.pop_gap
#check SK.thermal_cut
#print axioms SK.thermal_cut
#check SK.sq_nonnegative
#print axioms SK.sq_nonnegative
#check SK.weighted_cross
#print axioms SK.weighted_cross
