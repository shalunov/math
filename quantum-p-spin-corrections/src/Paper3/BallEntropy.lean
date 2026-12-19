module

public import Paper3.Witnesses
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {k R : ℕ}
theorem entropy_cont : Continuous High.h := by
  unfold High.h
  simp_rw [neg_mul]
  exact Real.continuous_mul_log.neg.sub
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

theorem product_mass (x y : Spin n) (u : ℝ) :
    High.mass x u y = u^(d x y) * (1-u)^(n-d x y) := by
  have hc := card_filter_add_card_filter_not (s:=univ) (fun i => x i ≠ y i)
  rw [card_univ,Fintype.card_fin] at hc
  unfold High.mass High.dist
  rw [prod_ite,prod_const,prod_const]
  congr 2
  omega

theorem mass_floor (hn : 0 < n) (hR : 2*R ≤ n) (x y : Spin n) (hy : d x y ≤ R) :
    Real.exp (-(n*High.h (R/(n:ℝ)))) ≤ High.mass x (R/(n:ℝ)) y := by
  let u := (R:ℝ)/n
  have hu := High.freq hn (show R ≤ n by omega)
  change u ∈ Set.Icc (0:ℝ) 1 at hu
  have hh : u ≤ 1-u := by
    have h : u ≤ 1/2 := (div_le_div_iff₀ (by positivity : (0:ℝ)<n)
      (by norm_num : (0:ℝ)<2)).mpr (by norm_cast; omega)
    linarith
  have he : n*u=(R:ℝ) := mul_div_cancel₀ _ (by positivity)
  have hf : n*(1-u)=((n-R:ℕ):ℝ) := by rw [Nat.cast_sub (by omega : R ≤ n)]; linarith
  have e : Real.exp (-(n*High.h u)) = u^R * (1-u)^(n-R) := by
    rw [High.at_freq hu.1 he,High.at_freq (sub_nonneg.mpr hu.2) hf,← Real.exp_add,High.h]
    congr 1; ring
  have h₁ := pow_le_pow_left₀ hu.1 hh (R-d x y)
  have h₂ := pow_nonneg (sub_nonneg.mpr hu.2) (n-R)
  rw [product_mass]
  change Real.exp (-(n*High.h u)) ≤ u^(d x y)*(1-u)^(n-d x y)
  rw [e,show n-d x y=R-d x y+(n-R) by omega,pow_add]
  have h₃ : u^R = u^(d x y)*u^(R-d x y) := by rw [← pow_add,Nat.add_sub_of_le hy]
  rw [h₃,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ h₂) (pow_nonneg hu.1 _)

theorem ball_bound (hn : 0 < n) (hR : 2*R ≤ n) (x : Spin n) :
    (#(ball x R) : ℝ) ≤ Real.exp (n*High.h (R/(n:ℝ))) := by
  have hu := High.freq hn (show R ≤ n by omega)
  have hh := (sum_le_sum (s:=ball x R) (fun y hy =>
    mass_floor hn hR x y (mem_filter.mp hy).2)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => High.mass_nn x y hu))
  rw [High.normalized,sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hh
  exact hh

theorem tuple_bound (hn : 0 < n) {m : ℕ} (hb : 2*(k*m+1) ≤ n) :
    (#(candidates n k m) : ℝ) ≤
    Real.exp (n*(Real.log 2+k*High.h ((k*m+1:ℕ)/(n:ℝ)))) := by
  let x : Spin n := fun _ => false
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (candidate_count x k m)
  push_cast at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (ball_bound hn hb x) k) (by positivity)).trans_eq ?_)
  rw [mul_add,mul_left_comm (n:ℝ) (k:ℝ),Real.exp_add]
  simp only [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
end Paper3.Cut
