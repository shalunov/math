import Arithmetic1639

/-! The three specified consecutive successor cardinals. -/
set_option autoImplicit false
set_option warningAsError true
open Cardinal
namespace IU1639
universe u

theorem succ_one : Order.succ (ℵ₁ : Cardinal.{u}) = ℵ_ 2 := by
  rw [succ_aleph,one_add_one_eq_two]

theorem succ_two : Order.succ (ℵ_ 2 : Cardinal.{u}) = ℵ_ 3 := by
  rw [succ_aleph]
  rfl

theorem succ_three : Order.succ (ℵ_ 3 : Cardinal.{u}) = ℵ_ 4 := by
  rw [succ_aleph]
  rfl

theorem first_lt_second : (ℵ₁ : Cardinal.{u}) < ℵ_ 2 :=
  (Order.lt_succ _).trans_eq succ_one

theorem second_lt_third : (ℵ_ 2 : Cardinal.{u}) < ℵ_ 3 :=
  (Order.lt_succ _).trans_eq succ_two

theorem second_lt_fourth : (ℵ_ 2 : Cardinal.{u}) < ℵ_ 4 :=
  second_lt_third.trans ((Order.lt_succ _).trans_eq succ_three)

theorem second_regular : (ℵ_ 2 : Cardinal.{u}).IsRegular :=
  succ_one ▸ isRegular_succ aleph0_lt_aleph_one.le
end IU1639
