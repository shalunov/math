module

public import Minkowski50.Core

@[expose] public section

open Finset Real
namespace Inhomogeneous.Cert
noncomputable section
def W : ℕ := 1000000
def H : ℕ := 500
def B : ℕ := 100000000

def grad (x : ℕ) : ℝ := (x:ℝ)/H
def unit (x : ℕ) : ℝ := (x:ℝ)/W
def lg (x : ℕ) : ℝ := (x:ℝ)/B

lemma Wpos : 0 < (W : ℝ) := by norm_num [W]
lemma Hpos : 0 < (H : ℝ) := by norm_num [H]
lemma Bpos : 0 < (B : ℝ) := by norm_num [B]
lemma grad_pos {a : ℕ} (ha : 0 < a) : 0 < grad a :=
  div_pos (by exact_mod_cast ha) Hpos
lemma unit_nn (a : ℕ) : 0 ≤ unit a :=
  div_nonneg (Nat.cast_nonneg a) Wpos.le
lemma unit_pos {a : ℕ} (ha : 0 < a) : 0 < unit a :=
  div_pos (by exact_mod_cast ha) Wpos
lemma grad_mono {a b : ℕ} (h : a ≤ b) : grad a ≤ grad b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) Hpos.le
lemma unit_mono {a b : ℕ} (h : a ≤ b) : unit a ≤ unit b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) Wpos.le

/-- Scaled Taylor polynomial: n! B^n ∑_{k ≤ n} (y/B)^k / k!. -/
def taylor (y : ℕ) : ℕ → ℕ
 | 0 => 1
 | n+1 => y^(n+1) + (n+1)*B*taylor y n

lemma taylor_eq (y n : ℕ) :
    (taylor y n : ℝ) = ((n.factorial:ℝ)*B^n) *
      ∑ i ∈ range (n+1), (lg y)^i / i.factorial := by
  have hB := Bpos
  induction n with
  | zero => simp [taylor]
  | succ n ih =>
    rw [taylor, sum_range_succ, Nat.factorial_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, ih]
    have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
    have hf : 0 < (n.factorial:ℝ) := by positivity
    simp only [lg, div_pow]
    field_simp
    ring

def logOK (x y : ℕ) : Bool :=
  decide (x*(Nat.factorial 16)*B^16 ≤ H*taylor y 16)

lemma log_sound {x y : ℕ} (hx : 0 < x) (h : logOK x y = true) :
    log (grad x) ≤ lg y := by
  have hB := Bpos
  have hH := Hpos
  have hl : 0 ≤ lg y := div_nonneg (Nat.cast_nonneg _) hB.le
  have hs := sum_le_exp_of_nonneg hl 17
  apply (Real.log_le_iff_le_exp (grad_pos hx)).mpr
  apply le_trans _ hs
  have hq : (x:ℝ)*(Nat.factorial 16:ℝ)*(B:ℝ)^16 ≤ H*(taylor y 16 : ℝ) := by
    unfold logOK at h
    exact_mod_cast of_decide_eq_true h
  have hf : 0 < (Nat.factorial 16:ℝ) := by positivity
  rw [taylor_eq] at hq
  unfold grad
  rw [div_le_iff₀ hH]
  apply (mul_le_mul_iff_left₀ (mul_pos hf (pow_pos hB 16))).mp
  convert hq using 1 <;> first | rfl | ring

def bound (c t m : ℝ) : ℝ := 2 - 2/c - (1+t)*log c/2+t*m

lemma bound_interval {l h c t m z : ℝ} (hl : 0 < l) (hlc : l ≤ c) (hch : c ≤ h)
    (ht : 0 ≤ t) (hb : z ≤ bound l t m) (he : z ≤ bound h t m) :
    z ≤ bound c t m := by
  have hc := hl.trans_le hlc
  have hh := hc.trans_le hch
  have ht' : 0 ≤ 1+t := by linarith
  by_cases hmid : (1+t)*c ≤ 4
  · have hg := Real.log_le_sub_one_of_pos (div_pos hc hl)
    rw [Real.log_div hc.ne' hl.ne'] at hg
    have hk : (1+t)*(c/l-1) ≤ 4/l - 4/c := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hlc) (sub_nonneg.mpr hmid)]
    have hk' := (mul_le_mul_of_nonneg_left hg ht').trans hk
    unfold bound at *
    simp only [div_eq_mul_inv] at hk' hb he ⊢
    linarith
  · have hg := Real.log_le_sub_one_of_pos (div_pos hc hh)
    rw [Real.log_div hc.ne' hh.ne'] at hg
    have hk : (1+t)*(c/h-1) ≤ 4/h - 4/c := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hch) (sub_nonneg.mpr (le_of_not_ge hmid))]
    have hk' := (mul_le_mul_of_nonneg_left hg ht').trans hk
    unfold bound at *
    simp only [div_eq_mul_inv] at hk' hb he ⊢
    linarith

lemma bound_segment {c t T t' m z : ℝ} (hl : t ≤ t') (hu : t' ≤ T)
    (ha : z ≤ bound c t m) (hb : z ≤ bound c T m) :
    z ≤ bound c t' m := by
  unfold bound at *
  by_cases h : 0 ≤ m-log c/2
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) h]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (neg_nonneg.mpr (le_of_not_ge h))]

end
end Inhomogeneous.Cert
