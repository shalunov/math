module

public import Packing
public import Mathlib.FieldTheory.Finite.GaloisField

/-! Parameter choice for the explicit two-characteristic graph. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Index
open Real
open scoped Classical
variable {d m j : ℕ} {B M : ℝ}

lemma size_exists {p : ℕ} [Fact p.Prime] (hp : p ≤ 3) (hd : 0 < d) :
    ∃ r : ℕ, @Size (GaloisField p r) (Fintype.ofFinite _) d := by
  obtain ⟨n,hu,hv⟩ := exists_nat_pow_near (show 1 ≤ 8*d by omega)
    (Fact.out (p:=p.Prime)).one_lt
  refine ⟨n+1,?_⟩
  letI : Fintype (GaloisField p (n+1)) := Fintype.ofFinite _
  unfold Size
  rw [← Nat.card_eq_fintype_card,GaloisField.card p _ (Nat.succ_ne_zero _)]
  exact ⟨hv.le,by rw [pow_succ]; exact (Nat.mul_le_mul hu hp).trans (by omega)⟩

lemma test_bound (hj : 0 < j) : (tests (j^4) : ℝ) ≤ 9073 * (j:ℝ)^5 := by
  have hx : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hl : log (24*(j:ℝ)^4) ≤ 28*j := by
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show 0 < (j:ℝ) by positivity),
      Real.log_le_sub_one_of_pos (show (0:ℝ) < 24 by norm_num)]
  have hn := Real.log_nonneg (show 1 ≤ 24*(j:ℝ)^4 from
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hx))
  unfold tests
  push_cast
  apply le_trans (Nat.ceil_lt_add_one (by positivity)).le
  have ho := one_le_pow₀ hx (n:=5)
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 324*(j:ℝ)^4 by positivity)]

lemma parameters (hB : 2 < B) (hM : 0 < M) :
    ∃ d m : ℕ, 0 < d ∧ m ≤ d ∧ ((2*(d+m):ℕ):ℝ)/d < B ∧
      M < 1 + (m:ℝ)/(36 * Real.sqrt (tests d)) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max (36^2*9073*M^2) (2/(B-2)))
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hj
  have hx : 0 < (j:ℝ) := (by positivity : 0 < 36^2*9073*M^2).trans hl
  have hy : 0 < j := by exact_mod_cast hx
  have hd : 0 < j^4 := by positivity
  refine ⟨j^4,j^3,hd,Nat.pow_le_pow_right hy (by decide),?_,?_⟩
  · push_cast
    rw [div_lt_iff₀ (by positivity)]
    have he := (div_lt_iff₀ (sub_pos.mpr hB)).mp hr
    linarith [mul_lt_mul_of_pos_right he (show 0 < (j:ℝ)^3 by positivity)]
  · have ht := tests_pos hd
    apply lt_add_of_nonneg_of_lt (by norm_num)
    rw [lt_div_iff₀ (by positivity),Nat.cast_pow]
    suffices h : (M * (36 * Real.sqrt (tests (j^4))))^2 < ((j:ℝ)^3)^2 from
      lt_of_not_ge (fun he => (not_le.mpr h) (pow_le_pow_left₀ (by positivity) he 2))
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    linarith [mul_lt_mul_of_pos_right hl (show 0 < (j:ℝ)^5 by positivity),
      mul_le_mul_of_nonneg_left (test_bound hy) (show 0 ≤ M^2 * 36^2 by positivity)]
end Index
