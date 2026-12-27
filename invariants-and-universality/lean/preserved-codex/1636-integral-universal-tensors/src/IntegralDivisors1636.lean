import IntegralSpan1636

/-! A generator attaining the exponent is pure. The calculation uses
integer coefficients and also applies to nonprime cyclic orders. -/
noncomputable section
namespace IU.Model1636.Integral
variable {M : Type} [AddCommGroup M] {x y : M} {k t : ℤ} {d : ℕ}

theorem cyclic_coeff (hd : 0 < d) (hx : addOrderOf x = d)
    (hy : d • y = 0) (he : k • x = t • y) : ∃ b : ℤ, (d : ℤ) ∣ k - t*b := by
  let a : ℤ := d
  let g : ℤ := Int.gcd t a
  have hne : a ≠ 0 := by unfold a; exact_mod_cast hd.ne'
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left t a
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right t a
  change t = g * u at hu
  change a = g * v at hv
  have hv' : v ≠ 0 := fun hz => hne (by rw [hv,hz,mul_zero])
  have hmul : v * t = a * u := by rw [hu,hv];ring
  have hdiv : a ∣ v * k := by
    change (d : ℤ) ∣ _
    rw [← hx,addOrderOf_dvd_iff_zsmul_eq_zero, mul_smul,he,← mul_smul,hmul,
      mul_comm a,mul_smul]
    have ha : a • y = 0 := by simpa [a] using hy
    rw [ha,smul_zero]
  rw [hv,mul_comm g] at hdiv
  obtain ⟨w,hw⟩ := (Int.mul_dvd_mul_iff_left hv').mp hdiv
  refine ⟨t.gcdA a * w,t.gcdB a * w,?_⟩
  change k - _ = a * _
  rw [hw,show g = _ from Int.gcd_eq_gcd_ab t a]
  ring
end IU.Model1636.Integral
