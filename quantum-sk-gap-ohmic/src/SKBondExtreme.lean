module
public import SKBondSign

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S : Finset (Bond n)} {i e : Bond n} {f : Twins n → ℝ} {L : ℝ}

theorem exchange_full (h : TwistControl L ∅ f) (x : Twins n) (S : Finset (Bond n)) :
    f x - f (exchange S x) = ∑ e ∈ S, 2*L*jumpL e x := by
  induction S using Finset.induction_on with
  | empty =>
    rw [show exchange ∅ x = x by ext i <;> simp [exchange,switchAt],sub_self,Finset.sum_empty]
  | @insert e S a ih =>
    have u := h.exactEdge e (by simp) (exchange S x)
    have j : exchange {e} (exchange S x) = exchange (insert e S) x := by
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
        by_cases k : i=e <;> simp [exchange,switchAt,k,a]
    rw [j,show jumpL e (exchange S x) = jumpL e x by simp [jumpL,exchange,switchAt,a]] at u
    rw [sum_insert a]
    linarith

theorem linear_endpoint (h : TwistControl L ∅ f) (x : Twins n) :
    f x = linear (fun _ => L) x.1 + linear (fun _ => -L) x.2 := by
  have u := exchange_full h x Finset.univ
  rw [show exchange Finset.univ x = x.swap by ext i <;> simp [exchange,switchAt],h.odd] at u
  simp only [linear,neg_mul,sum_neg_distrib]
  simp only [jumpL,mul_sub,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum] at u
  simp only [← Finset.mul_sum]
  linarith

theorem linear_integrable (a : Sample n) :
    Integrable (fun g => Real.exp (linear a g)) (disorder n) := by
  by_contra u
  exact (Real.exp_pos _).ne' ((laplace a).symm.trans (integral_undef u))

theorem extremal_mgf (h : TwistControl L ∅ f) :
    Integrable (fun x => Real.exp (f x)) (twins n) ∧
    (∫ x, Real.exp (f x) ∂twins n) ≤ Real.exp (n^2*L^2) := by
  simp_rw [linear_endpoint h,Real.exp_add]
  exact ⟨(linear_integrable (fun _ => L)).mul_prod (linear_integrable (fun _ => -L)),by
    rw [integral_prod_mul (fun g : Sample n => Real.exp (linear (fun _ => L) g))
      (fun g => Real.exp (linear (fun _ => -L) g)),laplace,laplace,← Real.exp_add]
    refine le_of_eq (congrArg Real.exp ?_)
    simp [Bond,sq]⟩

theorem exp_pair (a b c : ℝ) (h : |a-b| ≤ 2*|c|) :
    Real.exp a + Real.exp b ≤ Real.exp ((a+b)/2+c) + Real.exp ((a+b)/2-c) := by
  have p : Real.cosh ((a-b)/2) ≤ Real.cosh c := by
    rw [Real.cosh_le_cosh,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  rw [Real.cosh_eq,Real.cosh_eq,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2)] at p
  have j := mul_le_mul_of_nonneg_left p (Real.exp_pos ((a+b)/2)).le
  rw [mul_add,mul_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,
    show (a+b)/2+(a-b)/2 = a by ring,show (a+b)/2 + -((a-b)/2) = b by ring,← sub_eq_add_neg] at j
  exact j

-- REPORTS
end SK
end
end
#check SK.exchange_full
#print axioms SK.exchange_full
#check SK.linear_endpoint
#print axioms SK.linear_endpoint
#check SK.linear_integrable
#print axioms SK.linear_integrable
#check SK.extremal_mgf
#print axioms SK.extremal_mgf
#check SK.exp_pair
#print axioms SK.exp_pair
