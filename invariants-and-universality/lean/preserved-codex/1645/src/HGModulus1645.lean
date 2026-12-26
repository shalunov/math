import HGOperations1645
import Mathlib.Data.Nat.Choose.Basic

/-! Moduli for the central coordinate. The even exponent law uses
    half its exponent so the binomial term is killed as well. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645.HG
open Cardinal IU1631
open scoped Classical
universe u
variable {a : Cardinal.{u}}

def modulus : Law → ℕ
  | .two => 2
  | .small _ => 2
  | .derived n _ => n
  | .exponent e _ => if Odd e then e else e / 2

theorem modulus_ge (L : Law) : 2 ≤ modulus L := by
  cases L with
  | two | small _ => exact le_rfl
  | derived _ h => exact h
  | exponent e he =>
    change 2 ≤ (if Odd e then e else e / 2)
    split
    · omega
    · rename_i h
      have : e ≠ 3 := by
        rintro rfl
        exact h ⟨1,rfl⟩
      omega

theorem even_dvd {e : ℕ} (h : ¬Odd e) :
    e / 2 ∣ e ∧ e / 2 ∣ e.choose 2 := by
  have ht : e = 2 * (e / 2) := by
    by_contra he
    exact h ⟨e / 2, by omega⟩
  refine ⟨⟨2, by omega⟩, ⟨e - 1, ?_⟩⟩
  rw [Nat.choose_two_right, show e * (e-1) = 2 * (e / 2 * (e-1)) by
    rw [← mul_assoc, ← ht]]
  simp

theorem small_center (x y : X a 2) (hx : x ∈ center) (hy : y ∈ center) :
    x = unit ∨ y = unit ∨ x = y := by
  rcases x with ⟨l,r,c⟩
  rcases y with ⟨l',r',c'⟩
  change l = 0 ∧ r = 0 at hx
  change l' = 0 ∧ r' = 0 at hy
  obtain ⟨rfl,rfl⟩ := hx
  obtain ⟨rfl,rfl⟩ := hy
  have h : ∀ z t : ZMod 2, z = 0 ∨ t = 0 ∨ z = t := by decide
  rcases h c.down c'.down with hz | ht | hzt
  · have : c = 0 := ULift.ext hz
    exact Or.inl (by rw [this]; rfl)
  · have : c' = 0 := ULift.ext ht
    exact Or.inr (Or.inl (by rw [this]; rfl))
  · have : c = c' := ULift.ext hzt
    exact Or.inr (Or.inr (by rw [this]))

end IU1645.HG
end

#print axioms IU1645.HG.even_dvd
#print axioms IU1645.HG.small_center
