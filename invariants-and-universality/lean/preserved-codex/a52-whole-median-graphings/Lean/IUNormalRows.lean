import IURows
/-!
Normalizing finite nonnegative weights. The support sets for x and y
may differ. Everything is compared on their finite union.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}

variable {S : Finset X} {p q : X → ℝ} {a b R : ℝ}

theorem finite_l1 (h : ∀ z ∉ S, p z = 0) (k : ∀ z ∉ S, q z = 0) :
    l1 p q = ∑ z ∈ S, |p z - q z| :=
  (hasSum_sum_of_ne_finset_zero (s:=S) (f:=fun z => |p z - q z|)
    (fun z t => by simp [h z t,k z t])).tsum_eq

theorem scale_entry (ha : 0 < a) (hb : 0 < b) (p q : ℝ) (pos : 0 ≤ q) :
    |p / a - q / b| * a ≤ |p - q| + (q / b) * |b - a| := by
  rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
  have e : (p / a - q / b) * a = (p-q) + q / b * (b-a) := by
    rw [sub_mul,div_mul_cancel₀ _ ha.ne',mul_sub,div_mul_cancel₀ _ hb.ne']
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (div_nonneg pos hb.le)]

theorem normalize_bound (ha : 0 < a) (hb : 0 < b)
    (hp : ∀ z ∉ S, p z = 0) (hq : ∀ z ∉ S, q z = 0) (pos : ∀ z, 0 ≤ q z)
    (sp : ∑ z ∈ S, p z = a) (sq : ∑ z ∈ S, q z = b)
    (hl : ∀ z, |p z - q z| ≤ R) :
    l1 (fun z => p z / a) (fun z => q z / b) * a ≤ 2 * (S.card * R) := by
  have t : ∑ z ∈ S, |p z - q z| ≤ S.card * R := by
    simpa using sum_le_sum (s:=S) (fun z _ => hl z)
  have ab : |b - a| ≤ S.card * R := by
    have c := (abs_sum_le_sum_abs (fun z => p z - q z) S).trans t
    rw [sum_sub_distrib,sp,sq,abs_sub_comm] at c
    exact c
  rw [finite_l1 (S:=S) (fun z hz => by simp [hp z hz]) (fun z hz => by simp [hq z hz]),sum_mul]
  apply (sum_le_sum (s:=S) (fun z _ => scale_entry ha hb (p z) (q z) (pos z))).trans
  rw [sum_add_distrib,← sum_mul]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,sq,mul_inv_cancel₀ hb.ne',one_mul]
  linarith

end IUMedian
