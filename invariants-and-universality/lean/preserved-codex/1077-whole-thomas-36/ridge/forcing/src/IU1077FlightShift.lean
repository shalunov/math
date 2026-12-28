import IU1077FlightAxis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)
variable {t : G} {M : ℕ} (h : P.Launch t M)

include h
theorem flight_free (i : ℕ) : P.R 1 ≠ P.R (t^(i+1)) := by
  intro e
  have a := P.return_launch h (i+1)
  rw [← P.left (t^(i+1)),inv_pow,mul_inv_cancel,mul_one,h.base e] at a
  have := (P.at_launch h i).2
  omega

theorem flight_inj : Injective (fun i : ℕ => P.R (t^i)) := by
  have d (i j : ℕ) (l : i < j) : P.R (t^i) ≠ P.R (t^j) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [show i+1+k = i+(k+1) by omega,pow_add]
    intro e
    exact P.flight_free h k ((P.spin_left _ _ (t^i)).mp (by rwa [mul_one]))
  intro i j e
  exact le_antisymm (le_of_not_gt fun l => d j i l e.symm) (le_of_not_gt fun l => d i j l e)

theorem back_inj : Injective (fun i : ℕ => P.R (t⁻¹^i)) := by
  intro i j e
  apply P.flight_inj h
  have k := (P.spin_left _ _ (t^(i+j))).mpr e
  rw [inv_pow,inv_pow,pow_add,mul_inv_cancel_right,
    ((Commute.refl t).pow_pow i j).eq,mul_inv_cancel_right] at k
  exact k.symm

theorem flight_regular : ¬ IsOfFinOrder t := by
  intro f
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp f
  exact hn.ne' (P.flight_inj h (a₁ := n) (a₂ := 0) (by simp only [e,pow_zero]))

end
end IU1077.Spin
