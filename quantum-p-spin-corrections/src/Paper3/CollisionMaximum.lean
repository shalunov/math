module

public import Paper3.CollisionField
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.High
variable {p n : ℕ} {r x t : ℝ}
theorem noise_mgf (hn : 0 < n) (p : ℕ) (s : ℝ) :
    Integrable (fun g => Real.exp (s*noise g)) (disorder n p) ∧
    (∫ g, Real.exp (s*noise g) ∂disorder n p) ≤
      Real.exp ((n+1)*Real.log 2+s^2*(p.choose 2:ℝ)/4) := by
  let f (x : Spin n) (g : Couplings n p) := Real.exp (s*W g x)+Real.exp (-s*W g x)
  have hi (x : Spin n) : Integrable (f x) (disorder n p) := (W_exp_int x p s).add (W_exp_int x p (-s))
  have hu := integrable_finsetSum univ (fun x _ => hi x)
  have he (g : Couplings n p) : Real.exp (s*noise g) ≤ ∑ x, f x g := by
    obtain ⟨x,hx⟩ := noise_point g
    apply le_trans _ (single_le_sum (f:=fun y => f y g)
      (fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (mem_univ x))
    unfold f
    rw [hx]
    rcases le_total 0 (W g x) with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    rw [abs_of_nonpos h,mul_neg,← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hj := hu.mono' (f:=fun g => Real.exp (s*noise g))
    ((noise_int n p).aestronglyMeasurable.const_mul s).aemeasurable.exp.aestronglyMeasurable
    (ae_of_all _ fun g => by rw [Real.norm_eq_abs,Real.abs_exp]; exact he g)
  refine ⟨hj,(integral_mono hj hu he).trans ?_⟩
  rw [integral_finsetSum _ (fun x _ => hi x)]
  have hh (x : Spin n) : (∫ g, f x g ∂disorder n p) ≤ 2*Real.exp (s^2*(p.choose 2:ℝ)/4) := by
    unfold f
    rw [integral_add (W_exp_int x p s) (W_exp_int x p (-s)),two_mul]
    simpa only [neg_sq] using add_le_add (W_exp_bound hn x p s) (W_exp_bound hn x p (-s))
  refine (sum_le_sum (s:=univ) fun x _ => hh x).trans_eq ?_
  rw [sum_const,card_univ,card_spin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,add_mul,one_mul,
    Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  ring

theorem noise_chernoff (hn : 0 < n) (p : ℕ) (s : ℝ) :
    s*(∫ g, noise g ∂disorder n p) ≤ (n+1)*Real.log 2+s^2*(p.choose 2:ℝ)/4 := by
  let b := (n+1)*Real.log 2+s^2*(p.choose 2:ℝ)/4
  obtain ⟨hi,hh⟩ := noise_mgf hn p s
  have hu := (noise_int n p).const_mul s
  have ht := integral_mono (hu.add (integrable_const (1-b))) (hi.div_const (Real.exp b))
    (by intro g; simp only [Pi.add_apply]; rw [← Real.exp_sub]
        apply le_trans _ (Real.add_one_le_exp _); linarith)
  simp only [Pi.add_apply] at ht
  rw [integral_add hu (integrable_const _),integral_const,probReal_univ,one_smul,integral_const_mul,
    integral_div] at ht
  have h : s*(∫ g, noise g ∂disorder n p)+(1-b) ≤ 1 :=
    ht.trans ((div_le_one (Real.exp_pos _)).mpr hh)
  unfold b at h
  linarith

theorem noise_estimate (hn : 0 < n) (hp : 2 ≤ p) :
    (∫ g, noise g ∂disorder n p) ≤ errorCap n p := by
  have hc : 0 < (p.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos hp
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < errorCap n p := by unfold errorCap; positivity
  have hs : errorCap n p ^ 2 = (p.choose 2:ℝ)*(n+1)*Real.log 2 :=
    Real.sq_sqrt (by positivity)
  let s := 2*errorCap n p/(p.choose 2:ℝ)
  apply le_of_mul_le_mul_left _ (by unfold s; positivity : 0 < s)
  refine (noise_chernoff hn p s).trans_eq ?_
  unfold s
  field_simp
  linarith
end Paper3.High
