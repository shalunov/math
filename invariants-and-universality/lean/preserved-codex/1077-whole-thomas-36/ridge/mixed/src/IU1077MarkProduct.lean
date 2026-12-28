import IU1077MarkOverlap
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (z : ℤ → G)

def scan (i : ℤ) : G := Int.inductionOn' (motive := fun _ => G) i 0 1
  (fun j _ a => a*z j) (fun j _ a => a*(z (j-1))⁻¹)

theorem scan_zero : scan z 0 = 1 := Int.inductionOn'_self

theorem scan_succ (i : ℤ) : scan z (i+1) = scan z i * z i := by
  by_cases e : 0 ≤ i
  · exact Int.inductionOn'_add_one e
  have b : scan z ((i+1)-1) = scan z (i+1) * (z ((i+1)-1))⁻¹ :=
    Int.inductionOn'_sub_one (by omega)
  rw [add_sub_cancel_right] at b
  rw [b,inv_mul_cancel_right]

theorem scan_shift {m : ℤ} (p : ∀ i, z (i+m) = z i) (i : ℤ) :
    scan z (i+m) = scan z m * scan z i := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => rw [zero_add,scan_zero,mul_one]
  | succ i _ ih =>
    rw [show i+1+m = i+m+1 by omega,scan_succ,ih,p,scan_succ,mul_assoc]
  | pred i _ ih =>
    apply mul_right_cancel (b := z (i-1))
    have t := scan_succ z (i-1+m)
    rw [p,show i-1+m+1 = i+m by omega] at t
    rw [← t,ih,mul_assoc,← scan_succ,sub_add_cancel]

theorem scan_period {m : ℤ} (p : ∀ i, z (i+m) = z i) (i k : ℤ) :
    scan z (i+k*m) = scan z m ^ k * scan z i := by
  induction k using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ k _ ih =>
    rw [add_mul,one_mul,← add_assoc,scan_shift z p,ih,zpow_add,zpow_one,
      ((Commute.refl _).zpow_left k).eq,mul_assoc]
  | pred k _ ih =>
    apply mul_left_cancel (a := scan z m)
    rw [← scan_shift z p,sub_mul,one_mul,add_assoc,sub_add_cancel,ih,zpow_sub,zpow_one,
      ((Commute.refl _).zpow_left k).inv_right.eq,← mul_assoc,mul_inv_cancel_left]

end
end IU1077.Spin
