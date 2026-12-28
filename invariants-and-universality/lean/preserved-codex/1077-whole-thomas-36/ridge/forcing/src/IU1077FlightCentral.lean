import IU1077FlightShift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)
variable {t : G} {M : ℕ} (h : P.Launch t M)

def FiniteShadows := ∀ x : G, {A | ∃ a : G, P.R a = A ∧ P.e < P.d a 1 x}.Finite

theorem escape (fin : P.FiniteShadows) (x : G) (v : ℕ → G)
    (inj : Injective (fun i => P.R (v i))) : ∃ i, P.d (v i) 1 x ≤ P.e := by
  by_contra! ne
  apply Set.infinite_range_of_injective inj
  apply (fin x).subset
  rintro _ ⟨i,rfl⟩
  exact ⟨v i,rfl,ne i⟩

include h
theorem central_mark (fin : P.FiniteShadows) {y : G} (c : Commute y t) :
    ∃ k : ℤ, P.R (t^k) = P.R y := by
  obtain ⟨i,a⟩ := P.escape fin y⁻¹ (fun i => t^i) (P.flight_inj h)
  obtain ⟨j,b⟩ := P.escape fin y⁻¹ (fun j => t⁻¹^(j+1))
    (fun _ _ e => Nat.succ.inj (P.back_inj h e))
  have z := P.return_launch h i
  have g := (P.at_launch h j).2
  have q := P.tri 1 1 (t⁻¹^i) (t^(j+1))
  rw [P.sym 1 1 (t⁻¹^i)] at q
  have s := P.left (t⁻¹^i) (t^i) 1 y⁻¹
  rw [inv_pow,inv_mul_cancel,mul_one,← inv_pow,((c.inv_left.inv_right).pow_right i).eq.symm] at s
  rw [← s] at a
  have r := P.left (t^(j+1)) (t⁻¹^(j+1)) 1 y⁻¹
  rw [inv_pow,mul_inv_cancel,mul_one,(c.inv_left.pow_right _).eq.symm] at r
  rw [← inv_pow] at r
  rw [← r] at b
  have k := P.tri 1 (t⁻¹^i) (y⁻¹*t⁻¹^i) (t^(j+1))
  have m := P.tri 1 (y⁻¹*t⁻¹^i) (y⁻¹*t^(j+1)) (t^(j+1))
  rw [P.sym 1 (y⁻¹*t^(j+1)) (t^(j+1))] at m
  have := h.size
  apply P.flight_label h (i := i) (j := j+1)
  rw [← P.left y⁻¹ y,inv_mul_cancel]
  omega

end
end IU1077.Spin
