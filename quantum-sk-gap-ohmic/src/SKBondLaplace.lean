module
public import SKBondExtreme

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S : Finset (Bond n)} {i e : Bond n} {f : Twins n → ℝ} {L : ℝ}

theorem exchange_pair (h : TwistControl L (insert e S) f) (x : Twins n) :
    Real.exp (f x) + Real.exp (f (exchange {e} x)) ≤
      Real.exp (linearize f L e x) + Real.exp (linearize f L e (exchange {e} x)) := by
  have b := h.edge e (Finset.mem_insert_self ..) x
  unfold linearize
  rw [exchange_twice,jump_move,if_pos rfl,add_comm (f (exchange {e} x)),mul_neg,← sub_eq_add_neg]
  apply exp_pair
  rw [abs_mul,← mul_assoc]
  exact b.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self L]) (abs_nonneg _))

theorem symm_mgf (h : TwistControl L S f) :
    Integrable (fun x => Real.exp (f x)) (twins n) ∧
    (∫ x, Real.exp (f x) ∂twins n) ≤ Real.exp (n^2*L^2) := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact extremal_mgf h
  | @insert e S he ih =>
    obtain ⟨a,b⟩ := ih (linearize_next he h)
    have m := exchange_preserves ({e} : Finset (Bond n))
    have c := m.integrable_comp_of_integrable a
    have i : Integrable (fun x => Real.exp (f x)) (twins n) := by
      refine (a.add c).mono' h.meas.exp.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (le_add_of_nonneg_right (Real.exp_pos _).le).trans (exchange_pair h x)
    have k := m.integrable_comp_of_integrable i
    have r := integral_mono (i.add k) (a.add c) (exchange_pair h)
    simp only [Pi.add_apply] at r
    rw [integral_add i k,integral_add a c] at r
    simp only [Function.comp_def,exchange_integral i {e},exchange_integral a {e}] at r
    exact ⟨i,by linarith⟩

theorem edge_mgf {p : Sample n → ℝ} (m : Measurable p) (h : EdgeBound p L) (t : ℝ) :
    Integrable (fun x : Twins n => Real.exp (t*(p x.1-p x.2))) (twins n) ∧
      (∫ x : Twins n, Real.exp (t*(p x.1-p x.2)) ∂twins n) ≤ Real.exp (n^2*(|t| * L)^2) := by
  apply symm_mgf (S:=Finset.univ)
  constructor
  · exact measurable_const.mul ((m.comp measurable_fst).sub (m.comp measurable_snd))
  · intro x
    simp only [Prod.fst_swap,Prod.snd_swap]
    ring
  · simp
  intro i _ x
  have a := h x.1 (switchAt {i} x) i (fun j k => by simp [switchAt,k])
  have b := h x.2 (switchAt {i} x.swap) i (fun j k => by simp [switchAt,k])
  simp only [switchAt,Finset.mem_singleton,if_true,Prod.snd_swap] at a b
  rw [abs_sub_comm (x.2 i)] at b
  rw [← mul_sub,abs_mul,sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add a b))
    (abs_nonneg t)).trans_eq ?_
  unfold jumpL
  ring

-- REPORTS
end SK
end
end
#check SK.exchange_pair
#print axioms SK.exchange_pair
#check SK.symm_mgf
#print axioms SK.symm_mgf
#check SK.edge_mgf
#print axioms SK.edge_mgf
