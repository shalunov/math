import RR.Mesh
open Filter
open scoped Classical
namespace RR.Separation.Mesh
noncomputable section
variable {P N : Prop} {D : ℕ → ℕ → ℕ → Prop}

theorem bracket (g : Mesh P N D) (b : P ∨ N) (n : ℕ) :
    ∃ i j, low D n i ∧ high D n j ∧ (i:ℝ) ≤ (value D).val*2^n ∧
      (value D).val*2^n ≤ (j:ℝ) ∧ (j:ℝ) ≤ i+2 := by
  obtain ⟨i,j,l,h,t⟩ := narrow g b n
  exact ⟨i,j,l,h,(div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mp (from_low l),
    (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp (from_high g b h),by exact_mod_cast t⟩

theorem fine (d : ℕ) {x y : ℝ} (h : x < y) :
    ∃ n : ℕ, x*2^n + d*2 < y*2^n := by
  obtain ⟨n,a⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually
    (eventually_gt_atTop ((d:ℝ)*2/(y-x)))).exists
  exact ⟨n,by linarith [(div_lt_iff₀ (sub_pos.mpr h)).mp a]⟩

theorem lower_iff (g : Mesh P N D) (b : P ∨ N) (d u v : ℕ) :
    (u:ℝ) < d*(value D).val + v ↔ ∃ n i : ℕ, low D n i ∧ u*2^n < d*i + v*2^n := by
  constructor
  · intro p
    obtain ⟨n,t⟩ := fine d p
    obtain ⟨i,j,l,_,_,a,w⟩ := bracket g b n
    refine ⟨n,i,l,?_⟩
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    linarith [mul_le_mul_of_nonneg_left (a.trans w) (Nat.cast_nonneg (α:=ℝ) d)]
  rintro ⟨n,i,l,h⟩
  have t := (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mp (from_low l)
  have a := (Nat.cast_lt (α:=ℝ)).mpr h
  push_cast at a
  apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 2^n)).mp
  linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) d)]

theorem upper_iff (g : Mesh P N D) (b : P ∨ N) (d u v : ℕ) :
    d*(value D).val + v < (u:ℝ) ↔ ∃ n j : ℕ, high D n j ∧ d*j + v*2^n < u*2^n := by
  constructor
  · intro p
    obtain ⟨n,t⟩ := fine d p
    obtain ⟨i,j,_,h,a,_,w⟩ := bracket g b n
    refine ⟨n,j,h,?_⟩
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    have z : (j:ℝ) ≤ (value D).val*2^n + 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) d)]
  rintro ⟨n,j,l,h⟩
  have t := (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp (from_high g b l)
  have a := (Nat.cast_lt (α:=ℝ)).mpr h
  push_cast at a
  apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 2^n)).mp
  linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) d)]
end
end RR.Separation.Mesh
