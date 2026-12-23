module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem prime_power_socle {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime)
    (n : ℕ) {x y : A} (h : addOrderOf x = p^(n+1))
    (hy : y ∈ AddSubgroup.zmultiples x) (hy0 : y ≠ 0) :
    (p^n : ℕ) • x ∈ AddSubgroup.zmultiples y := by
  obtain ⟨j,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  let d := j.gcd (↑(p^(n+1)) : ℤ)
  have hdiv : d ∣ p^(n+1) := by
    change j.gcd (↑(p^(n+1)) : ℤ) ∣ _
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact Nat.gcd_dvd_right _ _
  obtain ⟨m,hm,hd⟩ := (Nat.dvd_prime_pow hp).mp hdiv
  have hmlt : m < n+1 := by
    apply lt_of_le_of_ne hm
    intro hm'
    have hh : (↑(p^(n+1)) : ℤ) ∣ j := by
      have hh := Int.gcd_dvd_left j (↑(p^(n+1)) : ℤ)
      change (d : ℤ) ∣ j at hh
      rwa [hd,hm'] at hh
    apply hy0
    apply addOrderOf_dvd_iff_zsmul_eq_zero.mp
    rw [h]
    exact hh
  have hle : d ∣ p^n := by
    rw [hd]
    exact pow_dvd_pow p (Nat.le_of_lt_succ hmlt)
  rw [← natCast_zsmul]
  apply (AddSubgroup.zmultiples_le_zmultiples_iff x (↑(p^n) : ℤ) j).mpr ?_
    (AddSubgroup.mem_zmultiples _)
  rw [h,Int.gcd_eq_natAbs_gcd_natAbs (↑(p^n) : ℤ) _,Int.natAbs_natCast,Int.natAbs_natCast,
    Nat.gcd_eq_left (pow_dvd_pow p (Nat.le_succ n))]
  exact hle

theorem prime_power_top_nonzero {A : Type u} [AddCommGroup A] {p : ℕ} (hp : p.Prime)
    (n : ℕ) {x : A} (h : addOrderOf x = p^(n+1)) : (p^n : ℕ) • x ≠ 0 := by
  intro hz
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
  rw [h] at hd
  have hlt : p^n < p^(n+1) := pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (pow_pos hp.pos _) hd)

#print axioms prime_power_socle
end
end IU.Root.Ch17.JointGroups
